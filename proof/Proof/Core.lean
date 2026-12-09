/-!
# A tiny calculus for "no silent trust"

The design note's goal is that a checked script goes wrong only in ways it
lists. This file states that goal as a theorem about a calculus small enough
to read in one sitting. `docs/core-calculus.md` explains it in prose.

The calculus has one piece of evidence, "this number is positive", standing
for every property a real script would track. A program can obtain it in
three ways, which are the options the design gives an author:

* `parse` checks the number and rejects the run if the check fails;
* `tryParse` checks the number and returns the answer as data;
* `assumed l` does not check, and records ledger entry `l` instead.

`div` is the one operation that needs the evidence. Dividing by a number
that an entry wrongly claimed to be positive is how a run goes wrong.

Nothing here models handles, phases, loops or a process being stopped.
-/

namespace Proof.Core

/-- The name of a ledger entry. -/
abbrev Label := Nat

inductive Ty where
  | nat
  | pos
  | unit
  | sum (a b : Ty)
  deriving DecidableEq, Repr

/-- Programs. Variables are de Bruijn indices: `var 0` is the nearest binder. -/
inductive Expr where
  | lit (n : Nat)
  | var (i : Nat)
  | letE (e body : Expr)
  | unit
  /-- Attempt operation `k` on the world. The outcome is data:
  `inl code` for a failure, `inr output` for a success. -/
  | run (k : Nat)
  /-- Check that a number is positive; reject the run if it is not. -/
  | parse (e : Expr)
  /-- Check that a number is positive; `inl ()` if not, `inr evidence` if so. -/
  | tryParse (e : Expr)
  /-- Take a number as positive on the word of ledger entry `l`. -/
  | assumed (l : Label) (e : Expr)
  /-- Drop the evidence and keep the number. -/
  | forget (e : Expr)
  /-- Divide a number by a positive number. -/
  | div (a b : Expr)
  | inl (e : Expr) (right : Ty)
  | inr (left : Ty) (e : Expr)
  /-- Both branches bind the payload as `var 0`. -/
  | caseOf (e onLeft onRight : Expr)
  deriving Repr

/-- Runtime values. A positive number remembers where its evidence came
from: `none` if a check produced it, `some l` if entry `l` was taken on
trust. The design erases this; it is kept here so that a run that goes wrong
can name the entry at fault. -/
inductive Val where
  | nat (n : Nat)
  | pos (n : Nat) (source : Option Label)
  | unit
  | inl (v : Val)
  | inr (v : Val)
  deriving DecidableEq, Repr

/-- The outside world: what attempting operation `k` yields. The theorem
quantifies over every world, so the script knows nothing about it. -/
abbrev World := Nat → Except Nat Nat

/-- How a run ends. -/
inductive Result where
  /-- Normally, with a value. A failed world operation ends here too, since
  its failure is data. -/
  | val (v : Val)
  /-- A `parse` rejected its input. -/
  | rejected
  /-- An operation relied on entry `l`, and what `l` claimed was false. -/
  | wrong (l : Label)
  /-- No rule applies. This is the outcome the theorem rules out. -/
  | stuck
  deriving DecidableEq, Repr

def Result.andThen (r : Result) (k : Val → Result) : Result :=
  match r with
  | .val v => k v
  | .rejected => .rejected
  | .wrong l => .wrong l
  | .stuck => .stuck

/-- Run a program in a world. There are no loops, so every run ends. -/
def eval (w : World) : List Val → Expr → Result
  | _, .lit n => .val (.nat n)
  | ρ, .var i =>
    match ρ[i]? with
    | some v => .val v
    | none => .stuck
  | ρ, .letE e body => (eval w ρ e).andThen fun v => eval w (v :: ρ) body
  | _, .unit => .val .unit
  | _, .run k =>
    match w k with
    | .ok output => .val (.inr (.nat output))
    | .error code => .val (.inl (.nat code))
  | ρ, .parse e =>
    (eval w ρ e).andThen fun
      | .nat 0 => .rejected
      | .nat (n + 1) => .val (.pos (n + 1) none)
      | _ => .stuck
  | ρ, .tryParse e =>
    (eval w ρ e).andThen fun
      | .nat 0 => .val (.inl .unit)
      | .nat (n + 1) => .val (.inr (.pos (n + 1) none))
      | _ => .stuck
  | ρ, .assumed l e =>
    (eval w ρ e).andThen fun
      | .nat n => .val (.pos n (some l))
      | _ => .stuck
  | ρ, .forget e =>
    (eval w ρ e).andThen fun
      | .pos n _ => .val (.nat n)
      | _ => .stuck
  | ρ, .div a b =>
    (eval w ρ a).andThen fun va =>
      (eval w ρ b).andThen fun vb =>
        match va, vb with
        | .nat _, .pos 0 (some l) => .wrong l
        | .nat m, .pos (n + 1) _ => .val (.nat (m / (n + 1)))
        | _, _ => .stuck
  | ρ, .inl e _ => (eval w ρ e).andThen fun v => .val (.inl v)
  | ρ, .inr _ e => (eval w ρ e).andThen fun v => .val (.inr v)
  | ρ, .caseOf e onLeft onRight =>
    (eval w ρ e).andThen fun
      | .inl v => eval w (v :: ρ) onLeft
      | .inr v => eval w (v :: ρ) onRight
      | _ => .stuck

/-- The type checker. `none` means the program is not accepted. -/
def infer : List Ty → Expr → Option Ty
  | _, .lit _ => some .nat
  | Γ, .var i => Γ[i]?
  | Γ, .letE e body => do
    let a ← infer Γ e
    infer (a :: Γ) body
  | _, .unit => some .unit
  | _, .run _ => some (.sum .nat .nat)
  | Γ, .parse e => do
    let a ← infer Γ e
    if a = .nat then some .pos else none
  | Γ, .tryParse e => do
    let a ← infer Γ e
    if a = .nat then some (.sum .unit .pos) else none
  | Γ, .assumed _ e => do
    let a ← infer Γ e
    if a = .nat then some .pos else none
  | Γ, .forget e => do
    let a ← infer Γ e
    if a = .pos then some .nat else none
  | Γ, .div a b => do
    let ta ← infer Γ a
    let tb ← infer Γ b
    if ta = .nat ∧ tb = .pos then some .nat else none
  | Γ, .inl e right => do
    let a ← infer Γ e
    some (.sum a right)
  | Γ, .inr left e => do
    let b ← infer Γ e
    some (.sum left b)
  | Γ, .caseOf e onLeft onRight => do
    let t ← infer Γ e
    match t with
    | .sum a b =>
      let tl ← infer (a :: Γ) onLeft
      let tr ← infer (b :: Γ) onRight
      if tl = tr then some tl else none
    | _ => none

/-- The ledger of a program: every entry it takes on trust. It is read off
the program text before anything runs. -/
def ledger : Expr → List Label
  | .lit _ => []
  | .var _ => []
  | .letE e body => ledger e ++ ledger body
  | .unit => []
  | .run _ => []
  | .parse e => ledger e
  | .tryParse e => ledger e
  | .assumed l e => l :: ledger e
  | .forget e => ledger e
  | .div a b => ledger a ++ ledger b
  | .inl e _ => ledger e
  | .inr _ e => ledger e
  | .caseOf e onLeft onRight => ledger e ++ ledger onLeft ++ ledger onRight

/-- Whether a program contains a `parse`, and so may reject its input. In
the design this is the abort effect in the program's type. -/
def mayReject : Expr → Bool
  | .lit _ => false
  | .var _ => false
  | .letE e body => mayReject e || mayReject body
  | .unit => false
  | .run _ => false
  | .parse _ => true
  | .tryParse e => mayReject e
  | .assumed _ e => mayReject e
  | .forget e => mayReject e
  | .div a b => mayReject a || mayReject b
  | .inl e _ => mayReject e
  | .inr _ e => mayReject e
  | .caseOf e onLeft onRight => mayReject e || mayReject onLeft || mayReject onRight

/-- A value is what its type says, given the entries in `L`. Evidence from
a check is true. Evidence taken on trust may be false, but then it names an
entry of `L`. -/
inductive ValOk (L : List Label) : Val → Ty → Prop where
  | nat (n : Nat) : ValOk L (.nat n) .nat
  | checked (n : Nat) (h : 0 < n) : ValOk L (.pos n none) .pos
  | trusted (n : Nat) (l : Label) (h : l ∈ L) : ValOk L (.pos n (some l)) .pos
  | unit : ValOk L .unit .unit
  | inl (v : Val) (a b : Ty) (h : ValOk L v a) : ValOk L (.inl v) (.sum a b)
  | inr (v : Val) (a b : Ty) (h : ValOk L v b) : ValOk L (.inr v) (.sum a b)

/-- The ways a run of `e` may end, according to what `e` lists. -/
def Listed (e : Expr) (τ : Ty) : Result → Prop
  | .val v => ValOk (ledger e) v τ
  | .rejected => mayReject e = true
  | .wrong l => l ∈ ledger e
  | .stuck => False

/-! ## Proof of the goal

The proof generalises the statement to open programs: any environment
whose values fit their types, and any ledger that contains the program's
own. -/

/-- The endings that the generalised lemma allows: values of the type under
ledger `L`, a rejection only if `mayRej` holds, going wrong only on an entry
of `L`, and never stuck. -/
def Ends (L : List Label) (mayRej : Bool) (τ : Ty) : Result → Prop
  | .val v => ValOk L v τ
  | .rejected => mayRej = true
  | .wrong l => l ∈ L
  | .stuck => False

/-- Allowing rejection in more places keeps every allowed ending allowed. -/
theorem Ends.weaken {L b b' τ r} (h : Ends L b τ r) (hb : b = true → b' = true) :
    Ends L b' τ r := by
  cases r with
  | val v => exact h
  | rejected => exact hb h
  | wrong l => exact h
  | stuck => exact h.elim

/-- Sequencing ends as allowed if the first part does and the rest does for
every value the first part may give. -/
theorem Ends.andThen {L b σ τ r} {k : Val → Result} (h : Ends L b σ r)
    (hk : ∀ v, ValOk L v σ → Ends L b τ (k v)) : Ends L b τ (r.andThen k) := by
  cases r with
  | val v => exact hk v h
  | rejected => exact h
  | wrong l => exact h
  | stuck => exact h.elim

/-- With `L` the program's own ledger, the allowed endings are the listed ones. -/
theorem Ends.listed {e τ r} (h : Ends (ledger e) (mayReject e) τ r) : Listed e τ r := by
  cases r <;> exact h

/-- An environment whose values fit their types under ledger `L`. -/
inductive EnvOk (L : List Label) : List Val → List Ty → Prop where
  | nil : EnvOk L [] []
  | cons {v ρ τ Γ} : ValOk L v τ → EnvOk L ρ Γ → EnvOk L (v :: ρ) (τ :: Γ)

/-- Looking up a typed variable in a fitting environment finds a fitting value. -/
theorem EnvOk.lookup {L ρ Γ} (h : EnvOk L ρ Γ) :
    ∀ {i : Nat} {τ}, Γ[i]? = some τ → ∃ v, ρ[i]? = some v ∧ ValOk L v τ := by
  induction h with
  | nil => intro i τ hi; simp at hi
  | cons hv _ ih =>
    intro i τ hi
    cases i with
    | zero => simp at hi; subst hi; exact ⟨_, rfl, hv⟩
    | succ i => simpa using ih (by simpa using hi)

/-- Inverting a successful `Option.bind`. -/
theorem bind_eq_some' {α β} {o : Option α} {f : α → Option β} {b : β}
    (h : o.bind f = some b) : ∃ a, o = some a ∧ f a = some b := by
  cases o with
  | none => simp at h
  | some a => exact ⟨a, rfl, h⟩

/-- Inverting a successful guarded `some`. -/
theorem ite_eq_some' {p : Prop} [Decidable p] {α} {x y : α}
    (h : (if p then some x else none) = some y) : p ∧ x = y := by
  split at h <;> simp_all

/-- The generalised goal: in any environment that fits its types, under any
ledger `L` containing the program's own, a checked program ends as allowed. -/
theorem eval_ends (w : World) (L : List Label) (e : Expr) :
    ∀ {Γ ρ τ}, infer Γ e = some τ → EnvOk L ρ Γ → (∀ l ∈ ledger e, l ∈ L) →
      Ends L (mayReject e) τ (eval w ρ e) := by
  induction e with
  | lit n =>
    intro Γ ρ τ ht _ _
    cases ht
    exact ValOk.nat n
  | var i =>
    intro Γ ρ τ ht hρ _
    obtain ⟨v, hv, hvt⟩ := hρ.lookup ht
    simp only [eval, hv]
    exact hvt
  | letE e body ihe ihb =>
    intro Γ ρ τ ht hρ hL
    obtain ⟨a, ha, hb⟩ := bind_eq_some' ht
    simp only [eval]
    refine Ends.andThen ((ihe ha hρ fun l h => hL l (by simp [ledger, h])).weaken
      fun h => by simp [mayReject, h]) fun v hv => ?_
    exact (ihb hb (.cons hv hρ) fun l h => hL l (by simp [ledger, h])).weaken
      fun h => by simp [mayReject, h]
  | unit =>
    intro Γ ρ τ ht _ _
    cases ht
    exact ValOk.unit
  | run k =>
    intro Γ ρ τ ht _ _
    cases ht
    simp only [eval]
    split
    · exact ValOk.inr _ _ _ (.nat _)
    · exact ValOk.inl _ _ _ (.nat _)
  | parse e ih =>
    intro Γ ρ τ ht hρ hL
    obtain ⟨a, ha, hif⟩ := bind_eq_some' ht
    obtain ⟨rfl, rfl⟩ := ite_eq_some' hif
    simp only [eval]
    refine Ends.andThen ((ih ha hρ hL).weaken fun _ => rfl) fun v hv => ?_
    cases hv with
    | nat n =>
      cases n with
      | zero => rfl
      | succ n => exact ValOk.checked _ (Nat.succ_pos n)
  | tryParse e ih =>
    intro Γ ρ τ ht hρ hL
    obtain ⟨a, ha, hif⟩ := bind_eq_some' ht
    obtain ⟨rfl, rfl⟩ := ite_eq_some' hif
    simp only [eval]
    refine Ends.andThen (ih ha hρ hL) fun v hv => ?_
    cases hv with
    | nat n =>
      cases n with
      | zero => exact ValOk.inl _ _ _ .unit
      | succ n => exact ValOk.inr _ _ _ (.checked _ (Nat.succ_pos n))
  | assumed l e ih =>
    intro Γ ρ τ ht hρ hL
    obtain ⟨a, ha, hif⟩ := bind_eq_some' ht
    obtain ⟨rfl, rfl⟩ := ite_eq_some' hif
    simp only [eval]
    refine Ends.andThen (ih ha hρ fun l' h => hL l' (by simp [ledger, h])) fun v hv => ?_
    cases hv with
    | nat n => exact ValOk.trusted n l (hL l (by simp [ledger]))
  | forget e ih =>
    intro Γ ρ τ ht hρ hL
    obtain ⟨a, ha, hif⟩ := bind_eq_some' ht
    obtain ⟨rfl, rfl⟩ := ite_eq_some' hif
    simp only [eval]
    refine Ends.andThen (ih ha hρ hL) fun v hv => ?_
    cases hv with
    | checked n _ => exact ValOk.nat n
    | trusted n _ _ => exact ValOk.nat n
  | div a b iha ihb =>
    intro Γ ρ τ ht hρ hL
    obtain ⟨ta, hta, hrest⟩ := bind_eq_some' ht
    obtain ⟨tb, htb, hif⟩ := bind_eq_some' hrest
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ite_eq_some' hif
    simp only [eval]
    refine Ends.andThen ((iha hta hρ fun l h => hL l (by simp [ledger, h])).weaken
      fun h => by simp [mayReject, h]) fun va hva => ?_
    refine Ends.andThen ((ihb htb hρ fun l h => hL l (by simp [ledger, h])).weaken
      fun h => by simp [mayReject, h]) fun vb hvb => ?_
    cases hva with
    | nat m =>
      cases hvb with
      | checked n hn =>
        cases n with
        | zero => exact absurd hn (Nat.lt_irrefl 0)
        | succ n => exact ValOk.nat _
      | trusted n l hl =>
        cases n with
        | zero => exact hl
        | succ n => exact ValOk.nat _
  | inl e right ih =>
    intro Γ ρ τ ht hρ hL
    obtain ⟨a, ha, hs⟩ := bind_eq_some' ht
    cases hs
    simp only [eval]
    exact Ends.andThen (ih ha hρ hL) fun v hv => ValOk.inl _ _ _ hv
  | inr left e ih =>
    intro Γ ρ τ ht hρ hL
    obtain ⟨b, hb, hs⟩ := bind_eq_some' ht
    cases hs
    simp only [eval]
    exact Ends.andThen (ih hb hρ hL) fun v hv => ValOk.inr _ _ _ hv
  | caseOf e onLeft onRight ihe ihl ihr =>
    intro Γ ρ τ ht hρ hL
    obtain ⟨t, hte, hm⟩ := bind_eq_some' ht
    cases t with
    | sum a b =>
      obtain ⟨tl, htl, hrest⟩ := bind_eq_some' hm
      obtain ⟨tr, htr, hif⟩ := bind_eq_some' hrest
      obtain ⟨rfl, rfl⟩ := ite_eq_some' hif
      simp only [eval]
      refine Ends.andThen ((ihe hte hρ fun l h => hL l (by simp [ledger, h])).weaken
        fun h => by simp [mayReject, h]) fun v hv => ?_
      cases hv with
      | inl v _ _ hv =>
        exact (ihl htl (.cons hv hρ) fun l h => hL l (by simp [ledger, h])).weaken
          fun h => by simp [mayReject, h]
      | inr v _ _ hv =>
        exact (ihr htr (.cons hv hρ) fun l h => hL l (by simp [ledger, h])).weaken
          fun h => by simp [mayReject, h]
    | nat => simp at hm
    | pos => simp at hm
    | unit => simp at hm

/-- **The goal.** A checked program, run in any world, ends in a way it
lists: with a value of its type, with a rejection if it contains a `parse`,
or by going wrong on an entry of its own ledger. It never gets stuck.

Proved from `eval_ends`; `#print axioms` lists only `propext`. -/
theorem goes_wrong_only_as_listed (w : World) (e : Expr) (τ : Ty)
    (checked : infer [] e = some τ) : Listed e τ (eval w [] e) :=
  (eval_ends w (ledger e) e checked .nil fun _ h => h).listed

/-- A program that takes nothing on trust never goes wrong. -/
theorem empty_ledger_never_wrong (w : World) (e : Expr) (τ : Ty)
    (checked : infer [] e = some τ) (empty : ledger e = []) (l : Label) :
    eval w [] e ≠ .wrong l := by
  intro h
  have listed := goes_wrong_only_as_listed w e τ checked
  rw [h] at listed
  have mem : l ∈ ledger e := listed
  rw [empty] at mem
  simp at mem

/-- A program without `parse` never rejects. -/
theorem no_parse_never_rejects (w : World) (e : Expr) (τ : Ty)
    (checked : infer [] e = some τ) (noParse : mayReject e = false) :
    eval w [] e ≠ .rejected := by
  intro h
  have listed := goes_wrong_only_as_listed w e τ checked
  rw [h] at listed
  have may : mayReject e = true := listed
  rw [noParse] at may
  simp at may

/-- A checked program never reaches a state with no rule. -/
theorem never_stuck (w : World) (e : Expr) (τ : Ty)
    (checked : infer [] e = some τ) : eval w [] e ≠ .stuck := by
  intro h
  have listed := goes_wrong_only_as_listed w e τ checked
  rw [h] at listed
  exact listed

/-! ## What "an entry turned out false" means

`wrong l` names an entry, and the theorem above does not say that the entry
was false. To say it, compare the run with an audit of the same run, in
which every entry is checked when it is taken on trust. The design never
does this at run time: entries are erased. The results below say what
erasing them costs. If the audit finds no false entry, the ordinary run is
the same run. If the ordinary run goes wrong, the audit finds a false entry. -/

/-- Run a program with every entry checked at the moment it is taken on
trust: an `assumed l` that vouches for zero ends the run with `wrong l` on
the spot. Everything else is as in `eval`. -/
def audit (w : World) : List Val → Expr → Result
  | _, .lit n => .val (.nat n)
  | ρ, .var i =>
    match ρ[i]? with
    | some v => .val v
    | none => .stuck
  | ρ, .letE e body => (audit w ρ e).andThen fun v => audit w (v :: ρ) body
  | _, .unit => .val .unit
  | _, .run k =>
    match w k with
    | .ok output => .val (.inr (.nat output))
    | .error code => .val (.inl (.nat code))
  | ρ, .parse e =>
    (audit w ρ e).andThen fun
      | .nat 0 => .rejected
      | .nat (n + 1) => .val (.pos (n + 1) none)
      | _ => .stuck
  | ρ, .tryParse e =>
    (audit w ρ e).andThen fun
      | .nat 0 => .val (.inl .unit)
      | .nat (n + 1) => .val (.inr (.pos (n + 1) none))
      | _ => .stuck
  | ρ, .assumed l e =>
    (audit w ρ e).andThen fun
      | .nat 0 => .wrong l
      | .nat (n + 1) => .val (.pos (n + 1) (some l))
      | _ => .stuck
  | ρ, .forget e =>
    (audit w ρ e).andThen fun
      | .pos n _ => .val (.nat n)
      | _ => .stuck
  | ρ, .div a b =>
    (audit w ρ a).andThen fun va =>
      (audit w ρ b).andThen fun vb =>
        match va, vb with
        | .nat _, .pos 0 (some l) => .wrong l
        | .nat m, .pos (n + 1) _ => .val (.nat (m / (n + 1)))
        | _, _ => .stuck
  | ρ, .inl e _ => (audit w ρ e).andThen fun v => .val (.inl v)
  | ρ, .inr _ e => (audit w ρ e).andThen fun v => .val (.inr v)
  | ρ, .caseOf e onLeft onRight =>
    (audit w ρ e).andThen fun
      | .inl v => audit w (v :: ρ) onLeft
      | .inr v => audit w (v :: ρ) onRight
      | _ => .stuck


/-- The audit agrees with the ordinary run, or ends earlier on an entry of `L`. -/
def Agrees (L : List Label) (r r' : Result) : Prop :=
  r = r' ∨ ∃ l ∈ L, r' = .wrong l

/-- Agreement up to `L` is agreement up to any list containing `L`. -/
theorem Agrees.weaken {L L' r r'} (h : Agrees L r r') (hL : ∀ l ∈ L, l ∈ L') :
    Agrees L' r r' := by
  rcases h with h | ⟨l, hl, h⟩
  · exact .inl h
  · exact .inr ⟨l, hL l hl, h⟩

/-- Sequencing keeps agreement if both parts agree. -/
theorem Agrees.andThen {L r r'} {k k' : Val → Result} (h : Agrees L r r')
    (hk : ∀ v, Agrees L (k v) (k' v)) : Agrees L (r.andThen k) (r'.andThen k') := by
  rcases h with rfl | ⟨l, hl, rfl⟩
  · cases r with
    | val v => exact hk v
    | rejected => exact .inl rfl
    | wrong l => exact .inl rfl
    | stuck => exact .inl rfl
  · exact .inr ⟨l, hl, rfl⟩

/-- For any environment, the ordinary run and its audit agree, or the audit
ends earlier on an entry of the program's own ledger. -/
theorem eval_agrees_audit (w : World) (e : Expr) :
    ∀ ρ, Agrees (ledger e) (eval w ρ e) (audit w ρ e) := by
  induction e with
  | lit n => intro ρ; exact .inl rfl
  | var i => intro ρ; exact .inl rfl
  | unit => intro ρ; exact .inl rfl
  | run k => intro ρ; exact .inl rfl
  | letE e body ihe ihb =>
    intro ρ
    simp only [eval, audit]
    exact Agrees.andThen ((ihe ρ).weaken fun l h => by simp [ledger, h])
      fun v => (ihb (v :: ρ)).weaken fun l h => by simp [ledger, h]
  | parse e ih =>
    intro ρ
    simp only [eval, audit]
    exact Agrees.andThen (ih ρ) fun _ => .inl rfl
  | tryParse e ih =>
    intro ρ
    simp only [eval, audit]
    exact Agrees.andThen (ih ρ) fun _ => .inl rfl
  | assumed l e ih =>
    intro ρ
    simp only [eval, audit]
    refine Agrees.andThen ((ih ρ).weaken fun l h => by simp [ledger, h]) fun v => ?_
    cases v with
    | nat n =>
      cases n with
      | zero => exact .inr ⟨l, by simp [ledger], rfl⟩
      | succ n => exact .inl rfl
    | pos n s => exact .inl rfl
    | unit => exact .inl rfl
    | inl v => exact .inl rfl
    | inr v => exact .inl rfl
  | forget e ih =>
    intro ρ
    simp only [eval, audit]
    exact Agrees.andThen (ih ρ) fun _ => .inl rfl
  | div a b iha ihb =>
    intro ρ
    simp only [eval, audit]
    exact Agrees.andThen ((iha ρ).weaken fun l h => by simp [ledger, h])
      fun _ => Agrees.andThen ((ihb ρ).weaken fun l h => by simp [ledger, h])
        fun _ => .inl rfl
  | inl e right ih =>
    intro ρ
    simp only [eval, audit]
    exact Agrees.andThen (ih ρ) fun _ => .inl rfl
  | inr left e ih =>
    intro ρ
    simp only [eval, audit]
    exact Agrees.andThen (ih ρ) fun _ => .inl rfl
  | caseOf e onLeft onRight ihe ihl ihr =>
    intro ρ
    simp only [eval, audit]
    refine Agrees.andThen ((ihe ρ).weaken fun l h => by simp [ledger, h]) fun v => ?_
    cases v with
    | inl v => exact (ihl (v :: ρ)).weaken fun l h => by simp [ledger, h]
    | inr v => exact (ihr (v :: ρ)).weaken fun l h => by simp [ledger, h]
    | nat n => exact .inl rfl
    | pos n s => exact .inl rfl
    | unit => exact .inl rfl

/-- The ordinary run and its audit are the same run, unless the audit finds
a false entry. -/
theorem same_run_or_false_entry (w : World) (ρ : List Val) (e : Expr) :
    eval w ρ e = audit w ρ e ∨ ∃ l, audit w ρ e = .wrong l := by
  rcases eval_agrees_audit w e ρ with h | ⟨l, _, h⟩
  · exact .inl h
  · exact .inr ⟨l, h⟩

/-- **Going wrong means an entry was false.** If a run goes wrong, the audit
of that run finds an entry that vouched for zero. -/
theorem wrong_only_if_entry_false (w : World) (e : Expr) (l : Label)
    (h : eval w [] e = .wrong l) : ∃ l', audit w [] e = .wrong l' := by
  cases same_run_or_false_entry w [] e with
  | inl same => exact ⟨l, by rw [← same]; exact h⟩
  | inr found => exact found

/-- **True entries cost nothing.** If the audit finds no false entry, erasing
the checks changes nothing: the ordinary run is the audited run. -/
theorem true_entries_same_run (w : World) (e : Expr)
    (allTrue : ∀ l, audit w [] e ≠ .wrong l) : eval w [] e = audit w [] e := by
  cases same_run_or_false_entry w [] e with
  | inl same => exact same
  | inr found =>
    cases found with
    | intro l hl => exact absurd hl (allTrue l)

/-- The audit of a checked program blames only entries of that program's
ledger. The run and its audit agree, and the run goes wrong only on its own
ledger; or the audit stopped early, on an entry of that ledger. -/
theorem audit_blames_own_ledger (w : World) (e : Expr) (τ : Ty)
    (checked : infer [] e = some τ) (l : Label) (h : audit w [] e = .wrong l) :
    l ∈ ledger e := by
  rcases eval_agrees_audit w e [] with same | ⟨l', hl', found⟩
  · have listed := goes_wrong_only_as_listed w e τ checked
    rw [same, h] at listed
    exact listed
  · rw [h] at found
    cases found
    exact hl'

/-! ## Three ways to write the same script

Each script attempts operation 0 and divides 10 by its output. They differ
only in how they come by the evidence that the output is positive. -/

/-- Handle: check the output and give a case for each answer. -/
def handled : Expr :=
  .caseOf (.run 0)
    (.lit 0)
    (.caseOf (.tryParse (.var 0))
      (.lit 0)
      (.div (.lit 10) (.var 0)))

/-- Handle by rejection: check the output and stop the run if it is bad. -/
def parsed : Expr :=
  .caseOf (.run 0)
    (.lit 0)
    (.div (.lit 10) (.parse (.var 0)))

/-- Assume: take the output as positive under ledger entry 7. -/
def trusting : Expr :=
  .caseOf (.run 0)
    (.lit 0)
    (.div (.lit 10) (.assumed 7 (.var 0)))

/-- A world where operation 0 succeeds with output 5. -/
def kind : World := fun _ => .ok 5

/-- A world where operation 0 succeeds with output 0. -/
def harsh : World := fun _ => .ok 0

/-- A world where operation 0 fails with code 2. -/
def failing : World := fun _ => .error 2

-- All three are accepted, and what each lists differs.
example : infer [] handled = some .nat := by decide
example : infer [] parsed = some .nat := by decide
example : infer [] trusting = some .nat := by decide
example : ledger handled = [] ∧ mayReject handled = false := by decide
example : ledger parsed = [] ∧ mayReject parsed = true := by decide
example : ledger trusting = [7] ∧ mayReject trusting = false := by decide

-- In a kind world they agree.
example : eval kind [] handled = .val (.nat 2) := by decide
example : eval kind [] parsed = .val (.nat 2) := by decide
example : eval kind [] trusting = .val (.nat 2) := by decide

-- In a harsh world each ends in the way it listed.
example : eval harsh [] handled = .val (.nat 0) := by decide
example : eval harsh [] parsed = .rejected := by decide
example : eval harsh [] trusting = .wrong 7 := by decide

-- A failed operation is data in all three.
example : eval failing [] handled = .val (.nat 0) := by decide
example : eval failing [] parsed = .val (.nat 0) := by decide
example : eval failing [] trusting = .val (.nat 0) := by decide

/-! ## A false entry that is never used

This script takes zero as positive under entry 9 and then ignores it. -/

def idleTrust : Expr :=
  .letE (.assumed 9 (.lit 0)) (.lit 1)

-- The ordinary run never notices. The audit does.
example : eval kind [] idleTrust = .val (.nat 1) := by decide
example : audit kind [] idleTrust = .wrong 9 := by decide

-- The audit agrees with the ordinary run where every entry is true, and
-- finds the same entry where the ordinary run goes wrong.
example : audit kind [] trusting = .val (.nat 2) := by decide
example : audit harsh [] trusting = .wrong 7 := by decide

end Proof.Core
