/-!
# The handle form

The design note claims that a block with the two exits `out` and `fail` is
only surface syntax. It expands into a plain program with no `fail`, in
which every abandon is written out, and every run of that program releases
each handle exactly once. This file states the claim for blocks without
loops, nested blocks or calls. `docs/handle-form.md` explains it in prose.

    block --accepts--> yes or no
          --expand---> plain program --run--> clean, or what went wrong

`run` knows nothing about blocks or their rules. It is the independent judge.
-/

namespace Proof.Handles

abbrev Handle := Nat

/-- A block of the surface language, as the first statement and what
follows it. Every operation on the world can fail, and carries the block to
run when it does (`onFail`), which is the `x := op else handler` form of the
syntax sketch. A handler is a block, so it always leaves by `out` or `fail`. -/
inductive Block where
  /-- Leave normally. Nothing may still be held. -/
  | out
  /-- Leave with a failure. Everything still held is abandoned, newest first. -/
  | fail
  /-- Obtain a new handle. On failure nothing was acquired. -/
  | acquire (h : Handle) (onFail rest : Block)
  /-- Borrow a handle. It stays held whether or not the operation fails. -/
  | use (h : Handle) (onFail rest : Block)
  /-- Consume a handle. It is gone even when closing fails. -/
  | close (h : Handle) (onFail rest : Block)
  /-- Consume a handle. On failure it comes back and is still held. -/
  | publish (h : Handle) (onFail rest : Block)
  | branch (left right : Block)
  deriving DecidableEq, Repr

/-- A plain program: the same operations, with no `fail`. Each operation
names what follows when it fails and when it succeeds. -/
inductive Plain where
  | done
  | acquire (h : Handle) (failed ok : Plain)
  | use (h : Handle) (failed ok : Plain)
  | close (h : Handle) (failed ok : Plain)
  | publish (h : Handle) (failed ok : Plain)
  /-- Release a handle. Abandoning always releases it. -/
  | abandon (h : Handle) (next : Plain)
  | branch (left right : Plain)
  deriving DecidableEq, Repr

/-! ## The surface rules and the expansion

Both follow the handles held at each point, newest first. -/

/-- The surface rules. `held` is what the block holds on entry. -/
def accepts : List Handle → Block → Bool
  | held, .out => held.isEmpty
  | _, .fail => true
  | held, .acquire h onFail rest =>
    !held.contains h && accepts held onFail && accepts (h :: held) rest
  | held, .use h onFail rest =>
    held.contains h && accepts held onFail && accepts held rest
  | held, .close h onFail rest =>
    held.contains h && accepts (held.erase h) onFail && accepts (held.erase h) rest
  | held, .publish h onFail rest =>
    held.contains h && accepts held onFail && accepts (held.erase h) rest
  | held, .branch left right => accepts held left && accepts held right

/-- Abandon the given handles in order, then continue. -/
def abandonAll : List Handle → Plain → Plain
  | [], next => next
  | h :: older, next => .abandon h (abandonAll older next)

/-- Expand a block. The only real work is at `fail`, which becomes one
abandon for each handle held there. -/
def expand : List Handle → Block → Plain
  | _, .out => .done
  | held, .fail => abandonAll held .done
  | held, .acquire h onFail rest =>
    .acquire h (expand held onFail) (expand (h :: held) rest)
  | held, .use h onFail rest =>
    .use h (expand held onFail) (expand held rest)
  | held, .close h onFail rest =>
    .close h (expand (held.erase h) onFail) (expand (held.erase h) rest)
  | held, .publish h onFail rest =>
    .publish h (expand held onFail) (expand (held.erase h) rest)
  | held, .branch left right => .branch (expand held left) (expand held right)

/-! ## The judge

A plain program is run against a list of choices: whether each operation
succeeds, and which way each branch goes. When the list runs out, operations
succeed and branches go left. -/

/-- How a run of a plain program ends. -/
inductive Verdict where
  /-- Every handle that was acquired has been released. -/
  | clean
  /-- The program ended while still holding a handle. -/
  | leaked
  /-- A handle was used, closed or published while not held, or acquired
  while already held. -/
  | misused (h : Handle)
  /-- A handle was abandoned while a newer one was still held. -/
  | outOfOrder (h : Handle)
  deriving DecidableEq, Repr

/-- The next choice and the choices after it. -/
def nextChoice : List Bool → Bool × List Bool
  | [] => (true, [])
  | choice :: later => (choice, later)

/-- Run a plain program, tracking which handles are open, newest first. -/
def run : List Bool → List Handle → Plain → Verdict
  | _, held, .done => if held.isEmpty then .clean else .leaked
  | choices, held, .acquire h failed ok =>
    if held.contains h then .misused h
    else if (nextChoice choices).1 then run (nextChoice choices).2 (h :: held) ok
    else run (nextChoice choices).2 held failed
  | choices, held, .use h failed ok =>
    if !held.contains h then .misused h
    else if (nextChoice choices).1 then run (nextChoice choices).2 held ok
    else run (nextChoice choices).2 held failed
  | choices, held, .close h failed ok =>
    if !held.contains h then .misused h
    else if (nextChoice choices).1 then run (nextChoice choices).2 (held.erase h) ok
    else run (nextChoice choices).2 (held.erase h) failed
  | choices, held, .publish h failed ok =>
    if !held.contains h then .misused h
    else if (nextChoice choices).1 then run (nextChoice choices).2 (held.erase h) ok
    else run (nextChoice choices).2 held failed
  | choices, held, .abandon h next =>
    match held with
    | [] => .misused h
    | newest :: older => if newest = h then run choices older next else .outOfOrder h
  | choices, held, .branch left right =>
    if (nextChoice choices).1 then run (nextChoice choices).2 held left
    else run (nextChoice choices).2 held right

/-! ## The claim -/

/-- Abandoning everything held, newest first, ends clean. -/
theorem run_abandonAll (choices : List Bool) :
    ∀ held : List Handle, run choices held (abandonAll held .done) = .clean
  | [] => by simp [abandonAll, run]
  | h :: older => by simp [abandonAll, run, run_abandonAll choices older]

/-- From any held list, the expansion of an accepted block runs clean,
whatever the choices. -/
theorem run_expand (b : Block) :
    ∀ (held : List Handle) (choices : List Bool),
      accepts held b = true → run choices held (expand held b) = .clean := by
  induction b with
  | out =>
    intro held choices hacc
    simp [accepts] at hacc
    subst hacc
    simp [expand, run]
  | fail =>
    intro held choices _
    exact run_abandonAll choices held
  | acquire h onFail rest ihf ihr =>
    intro held choices hacc
    simp only [accepts, Bool.and_eq_true, Bool.not_eq_true'] at hacc
    obtain ⟨⟨hn, hf⟩, hr⟩ := hacc
    simp only [expand, run, hn, Bool.false_eq_true, ↓reduceIte]
    split
    · exact ihr _ _ hr
    · exact ihf _ _ hf
  | use h onFail rest ihf ihr =>
    intro held choices hacc
    simp only [accepts, Bool.and_eq_true] at hacc
    obtain ⟨⟨hc, hf⟩, hr⟩ := hacc
    simp only [expand, run, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · exact ihr _ _ hr
    · exact ihf _ _ hf
  | close h onFail rest ihf ihr =>
    intro held choices hacc
    simp only [accepts, Bool.and_eq_true] at hacc
    obtain ⟨⟨hc, hf⟩, hr⟩ := hacc
    simp only [expand, run, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · exact ihr _ _ hr
    · exact ihf _ _ hf
  | publish h onFail rest ihf ihr =>
    intro held choices hacc
    simp only [accepts, Bool.and_eq_true] at hacc
    obtain ⟨⟨hc, hf⟩, hr⟩ := hacc
    simp only [expand, run, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · exact ihr _ _ hr
    · exact ihf _ _ hf
  | branch left right ihl ihr =>
    intro held choices hacc
    simp only [accepts, Bool.and_eq_true] at hacc
    simp only [expand, run]
    split
    · exact ihl _ _ hacc.1
    · exact ihr _ _ hacc.2

/-- **Every accepted block releases every handle.** If the surface rules
accept a block, then every run of its expansion is clean, whichever
operations fail and whichever way the branches go: no handle is leaked, none
is used while not held, and abandons go newest first.

Proved from `run_expand`, taking nothing held on entry. -/
theorem accepted_blocks_run_clean (b : Block) (ok : accepts [] b = true)
    (choices : List Bool) : run choices [] (expand [] b) = .clean :=
  run_expand b [] choices ok

/-! ## The backup script of sketch 1

Handle 1 is the backup directory and handle 2 the staged archive. -/

def backup : Block :=
  .acquire 1 .fail <|   -- open the directory
  .use 1 .fail <|       -- list it
  .acquire 2 .fail <|   -- stage a new file in it
  .use 2 .fail <|       -- fill the file from `tar`
  .publish 2 .fail <|   -- publish it under today's name
  .use 1 .fail <|       -- remove the old backups
  .close 1 .fail <|     -- close the directory
  .out

example : accepts [] backup = true := by decide

-- When everything succeeds.
example : run [] [] (expand [] backup) = .clean := by decide
-- When `tar` fails: both handles are abandoned, the staged file first.
example : run [true, true, true, false] [] (expand [] backup) = .clean := by decide
-- When publishing fails: the staged file came back, so both are abandoned.
example : run [true, true, true, true, false] [] (expand [] backup) = .clean := by decide
-- When closing fails: the directory is gone anyway, so nothing is abandoned.
example : run [true, true, true, true, true, true, false] [] (expand [] backup) = .clean := by
  decide

-- What `fail` becomes while holding the staged file and the directory.
example : expand [2, 1] .fail = .abandon 2 (.abandon 1 .done) := by decide

/-! ## The rules are needed, and the judge can tell

Each block below breaks one rule. It is not accepted, and the run of its
expansion ends badly. -/

/-- Leaves by `out` while still holding the directory. -/
def forgetsToClose : Block :=
  .acquire 1 .fail .out

example : accepts [] forgetsToClose = false := by decide
example : run [] [] (expand [] forgetsToClose) = .leaked := by decide

/-- Uses the staged file after publishing it. -/
def usesAfterPublish : Block :=
  .acquire 2 .fail <| .publish 2 .fail <| .use 2 .fail .out

example : accepts [] usesAfterPublish = false := by decide
example : run [] [] (expand [] usesAfterPublish) = .misused 2 := by decide

/-- Treats a failed publish as if the staged file were gone. Its handler
leaves by `out`, which the rules refuse because the file came back. -/
def dropsReturnedHandle : Block :=
  .acquire 2 .fail <| .publish 2 .out .out

example : accepts [] dropsReturnedHandle = false := by decide
example : run [true, false] [] (expand [] dropsReturnedHandle) = .leaked := by decide

-- The judge also notices abandons in the wrong order, which no accepted
-- block produces.
example : run [] [2, 1] (.abandon 1 (.abandon 2 .done)) = .outOfOrder 1 := by decide

end Proof.Handles
