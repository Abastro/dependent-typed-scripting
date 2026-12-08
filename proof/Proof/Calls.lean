import Proof.Handles

/-!
# Calls that move handles

`Proof.Handles` covers blocks that keep their handles to themselves. Here a
block can call another block as a function, pass it some of its handles, and
get handles back from either exit. This is where the surface rules and the
judge stop keeping the same books: the rules follow who owns what, block by
block, while the judge still sees one list of open handles.

The plain programs and the judge are those of `Proof.Handles`, unchanged. A
call leaves no trace in the plain program. The callee's steps are written
out in place, and each of its exits continues with what the caller does next.
`docs/handle-form.md` explains the statement in prose.
-/

namespace Proof.Calls

open Proof.Handles (Handle Plain Verdict run abandonAll)

/-- A block of the surface language. The first seven forms are those of
`Proof.Handles.Block`. -/
inductive Block where
  /-- Leave normally, moving everything the block owns to its caller. -/
  | out
  /-- Leave with a failure. The block's exit contract says which handles go
  to the caller. The others are abandoned, newest first. -/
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
  /-- Run `body` as a function. It owns `takes` from then on. If it leaves by
  `out`, the caller receives `outGives` and goes on with `rest`. If it leaves
  by `fail`, the caller receives `failGives` and goes on with `onFail`. The
  two lists are the callee's exit contract, newest first. -/
  | call (takes outGives failGives : List Handle) (body onFail rest : Block)
  deriving DecidableEq, Repr

/-- The handles of `own` that are not in `moved`, in the same order. -/
def remaining (own moved : List Handle) : List Handle :=
  own.filter fun h => !moved.contains h

/-! ## The surface rules and the expansion -/

/-- The surface rules.

- `own` are the handles this block owns, newest first. Only these may be
  closed, published, passed to a call, or moved out.
- `outer` are handles of the blocks around it, all older. They may only be
  borrowed.
- `outGives` and `failGives` are the block's exit contract.

Three rules are about moving handles.

- `out` moves exactly what the contract says, and the block owns nothing else.
- `fail` may give back only the block's oldest handles: what it abandons,
  followed by what it gives, is what the block owns.
- A call may be passed only the caller's newest handles: what it passes,
  followed by what it keeps, is what the caller owns. -/
def accepts (own outer outGives failGives : List Handle) : Block → Bool
  | .out => own == outGives
  | .fail => own == remaining own failGives ++ failGives
  | .acquire h onFail rest =>
    !(own ++ outer).contains h
      && accepts own outer outGives failGives onFail
      && accepts (h :: own) outer outGives failGives rest
  | .use h onFail rest =>
    (own ++ outer).contains h
      && accepts own outer outGives failGives onFail
      && accepts own outer outGives failGives rest
  | .close h onFail rest =>
    own.contains h
      && accepts (own.erase h) outer outGives failGives onFail
      && accepts (own.erase h) outer outGives failGives rest
  | .publish h onFail rest =>
    own.contains h
      && accepts own outer outGives failGives onFail
      && accepts (own.erase h) outer outGives failGives rest
  | .branch left right =>
    accepts own outer outGives failGives left && accepts own outer outGives failGives right
  | .call takes calleeOut calleeFail body onFail rest =>
    own == takes ++ remaining own takes
      && accepts takes (remaining own takes ++ outer) calleeOut calleeFail body
      && accepts (calleeFail ++ remaining own takes) outer outGives failGives onFail
      && accepts (calleeOut ++ remaining own takes) outer outGives failGives rest

/-- Expand a block into a plain program. `afterOut` and `afterFail` are what
runs once the block has left by each exit.

`fail` becomes one abandon for each handle the block owns and does not give
back. A call becomes the expansion of its body, with the caller's `rest` and
`onFail` as the two continuations. -/
def expand (own failGives : List Handle) (afterOut afterFail : Plain) : Block → Plain
  | .out => afterOut
  | .fail => abandonAll (remaining own failGives) afterFail
  | .acquire h onFail rest =>
    .acquire h (expand own failGives afterOut afterFail onFail)
      (expand (h :: own) failGives afterOut afterFail rest)
  | .use h onFail rest =>
    .use h (expand own failGives afterOut afterFail onFail)
      (expand own failGives afterOut afterFail rest)
  | .close h onFail rest =>
    .close h (expand (own.erase h) failGives afterOut afterFail onFail)
      (expand (own.erase h) failGives afterOut afterFail rest)
  | .publish h onFail rest =>
    .publish h (expand own failGives afterOut afterFail onFail)
      (expand (own.erase h) failGives afterOut afterFail rest)
  | .branch left right =>
    .branch (expand own failGives afterOut afterFail left)
      (expand own failGives afterOut afterFail right)
  | .call takes calleeOut calleeFail body onFail rest =>
    expand takes calleeFail
      (expand (calleeOut ++ remaining own takes) failGives afterOut afterFail rest)
      (expand (calleeFail ++ remaining own takes) failGives afterOut afterFail onFail)
      body

/-- Whether a whole script is accepted: it starts owning nothing, and has no
caller to move a handle to. -/
def acceptsScript (b : Block) : Bool :=
  accepts [] [] [] [] b

/-- The plain program of a whole script. -/
def expandScript (b : Block) : Plain :=
  expand [] [] .done .done b

/-! ## The claim -/

/-- Abandoning the newest handles in order leaves the older ones held. -/
theorem run_abandonAll_append (choices : List Bool) (k : Plain) (rest : List Handle) :
    ∀ ab : List Handle, run choices (ab ++ rest) (abandonAll ab k) = run choices rest k
  | [] => by simp [abandonAll]
  | h :: ab => by simp [abandonAll, run, run_abandonAll_append choices k rest ab]

/-- From any handles owned and any older handles around, the expansion of an
accepted block runs clean, provided both exits continue cleanly with what
the contract gives. -/
theorem run_expand (b : Block) :
    ∀ (own outer outGives failGives : List Handle) (afterOut afterFail : Plain)
      (choices : List Bool),
      accepts own outer outGives failGives b = true →
      (∀ c, run c (outGives ++ outer) afterOut = .clean) →
      (∀ c, run c (failGives ++ outer) afterFail = .clean) →
      run choices (own ++ outer) (expand own failGives afterOut afterFail b) = .clean := by
  induction b with
  | out =>
    intro own outer outGives failGives afterOut afterFail choices hacc hout _
    simp only [accepts, beq_iff_eq] at hacc
    subst hacc
    exact hout choices
  | fail =>
    intro own outer outGives failGives afterOut afterFail choices hacc _ hfail
    simp only [accepts, beq_iff_eq] at hacc
    have e := congrArg (· ++ outer) hacc
    simp only [expand]
    rw [e, List.append_assoc, run_abandonAll_append]
    exact hfail choices
  | acquire h onFail rest ihf ihr =>
    intro own outer outGives failGives afterOut afterFail choices hacc hout hfail
    simp only [accepts, Bool.and_eq_true, Bool.not_eq_true'] at hacc
    obtain ⟨⟨hn, hf⟩, hr⟩ := hacc
    simp only [expand, run, hn, Bool.false_eq_true, ↓reduceIte]
    split
    · exact ihr (h :: own) _ _ _ _ _ _ hr hout hfail
    · exact ihf own _ _ _ _ _ _ hf hout hfail
  | use h onFail rest ihf ihr =>
    intro own outer outGives failGives afterOut afterFail choices hacc hout hfail
    simp only [accepts, Bool.and_eq_true] at hacc
    obtain ⟨⟨hc, hf⟩, hr⟩ := hacc
    simp only [expand, run, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · exact ihr own _ _ _ _ _ _ hr hout hfail
    · exact ihf own _ _ _ _ _ _ hf hout hfail
  | close h onFail rest ihf ihr =>
    intro own outer outGives failGives afterOut afterFail choices hacc hout hfail
    simp only [accepts, Bool.and_eq_true] at hacc
    obtain ⟨⟨hc, hf⟩, hr⟩ := hacc
    have hm : h ∈ own := by simpa using hc
    have hc' : (own ++ outer).contains h = true := by simp [hm]
    simp only [expand, run, hc', Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.erase_append_left outer hm]
    split
    · exact ihr (own.erase h) _ _ _ _ _ _ hr hout hfail
    · exact ihf (own.erase h) _ _ _ _ _ _ hf hout hfail
  | publish h onFail rest ihf ihr =>
    intro own outer outGives failGives afterOut afterFail choices hacc hout hfail
    simp only [accepts, Bool.and_eq_true] at hacc
    obtain ⟨⟨hc, hf⟩, hr⟩ := hacc
    have hm : h ∈ own := by simpa using hc
    have hc' : (own ++ outer).contains h = true := by simp [hm]
    simp only [expand, run, hc', Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.erase_append_left outer hm]
    split
    · exact ihr (own.erase h) _ _ _ _ _ _ hr hout hfail
    · exact ihf own _ _ _ _ _ _ hf hout hfail
  | branch left right ihl ihr =>
    intro own outer outGives failGives afterOut afterFail choices hacc hout hfail
    simp only [accepts, Bool.and_eq_true] at hacc
    simp only [expand, run]
    split
    · exact ihl own _ _ _ _ _ _ hacc.1 hout hfail
    · exact ihr own _ _ _ _ _ _ hacc.2 hout hfail
  | call takes calleeOut calleeFail body onFail rest ihb ihf ihr =>
    intro own outer outGives failGives afterOut afterFail choices hacc hout hfail
    simp only [accepts, Bool.and_eq_true, beq_iff_eq] at hacc
    obtain ⟨⟨⟨hown, hb⟩, hf⟩, hr⟩ := hacc
    have e := congrArg (· ++ outer) hown
    simp only [expand]
    rw [e, List.append_assoc]
    refine ihb takes _ _ _ _ _ _ hb (fun c => ?_) (fun c => ?_)
    · rw [← List.append_assoc]
      exact ihr _ _ _ _ _ _ _ hr hout hfail
    · rw [← List.append_assoc]
      exact ihf _ _ _ _ _ _ _ hf hout hfail

/-- **Every accepted script releases every handle, newest first.** If the
surface rules accept a script, then every run of its expansion is clean,
whichever operations fail and whichever way the branches go. In particular a
handle is abandoned only when no handle acquired after it is still open,
across callers and callees.

Proved from `run_expand`, starting owning nothing, with nothing around
and nothing to give. -/
theorem accepted_scripts_run_clean (b : Block) (ok : acceptsScript b = true)
    (choices : List Bool) : run choices [] (expandScript b) = .clean :=
  run_expand b [] [] [] [] .done .done choices ok
    (fun _ => by simp [run]) (fun _ => by simp [run])

/-! ## A function that returns a handle it created

The backup script again, with staging and filling the archive moved into a
function. Handle 1 is the backup directory and handle 2 the staged archive. -/

/-- Stage a file and fill it. Called owning nothing; its contract is that
`out` gives the file and `fail` gives nothing. -/
def stageAndFill : Block :=
  .acquire 2 .fail <|   -- stage a new file
  .use 2 .fail <|       -- fill it from `tar`
  .out

def backup : Block :=
  .acquire 1 .fail <|                     -- open the directory
  .use 1 .fail <|                         -- list it
  .call [] [2] [] stageAndFill .fail <|   -- get a filled file, or give up
  .publish 2 .fail <|                     -- publish it under today's name
  .use 1 .fail <|                         -- remove the old backups
  .close 1 .fail <|                       -- close the directory
  .out

example : acceptsScript backup = true := by decide

-- When everything succeeds.
example : run [] [] (expandScript backup) = .clean := by decide
-- When staging fails: the function has nothing to abandon, the caller
-- abandons the directory.
example : run [true, true, false] [] (expandScript backup) = .clean := by decide
-- When `tar` fails: the function abandons the file, then the caller abandons
-- the directory.
example : run [true, true, true, false] [] (expandScript backup) = .clean := by decide
-- When publishing fails: the file was moved to the caller, which abandons both.
example : run [true, true, true, true, false] [] (expandScript backup) = .clean := by decide

-- A `fail` inside the function, while it owns the file and the caller's
-- handler is about to abandon the directory.
example :
    expand [2] [] .done (.abandon 1 .done) .fail = .abandon 2 (.abandon 1 .done) := by
  decide

/-! ## A function that gives its argument back when it fails -/

/-- Publish the file. Called owning the file; its contract is that `out`
gives nothing and `fail` gives the file back. -/
def publishIt : Block :=
  .publish 2 .fail .out

def backupGivingBack : Block :=
  .acquire 1 .fail <|
  .acquire 2 .fail <|
  .call [2] [] [2] publishIt .fail <|
  .close 1 .fail <|
  .out

example : acceptsScript backupGivingBack = true := by decide
example : run [] [] (expandScript backupGivingBack) = .clean := by decide
-- When publishing fails: the function abandons nothing and gives the file
-- back, and the caller abandons the file, then the directory.
example : run [true, true, false] [] (expandScript backupGivingBack) = .clean := by decide

example :
    expandScript backupGivingBack =
      .acquire 1 .done
        (.acquire 2 (.abandon 1 .done)
          (.publish 2 (.abandon 2 (.abandon 1 .done)) (.close 1 .done .done))) := by
  decide

/-! ## A nested block

A block whose outcome the enclosing block does not inspect is a call that
moves nothing, with the same continuation for both exits. It may borrow an
outer handle, and its `fail` abandons only what it acquired itself. -/

def nested : Block :=
  .acquire 1 .fail <|
  .call [] [] [] (.use 1 .fail <| .acquire 2 .fail <| .fail)
    (.close 1 .fail .out) <|
  .close 1 .fail .out

example : acceptsScript nested = true := by decide
example : run [] [] (expandScript nested) = .clean := by decide
example : run [true, false] [] (expandScript nested) = .clean := by decide
example : run [true, true, false] [] (expandScript nested) = .clean := by decide

/-! ## The rules are needed, and the judge can tell

Each script below breaks one rule about moving handles. It is not accepted,
and the run of its expansion ends badly. -/

/-- Passes the directory to a function while keeping the newer file. The
function fails and abandons the directory first. -/
def passesOlderHandle : Block :=
  .acquire 1 .fail <|
  .acquire 2 .fail <|
  .call [1] [] [] .fail .fail .fail

example : acceptsScript passesOlderHandle = false := by decide
example : run [] [] (expandScript passesOlderHandle) = .outOfOrder 1 := by decide

/-- A function that fails, abandons its older handle and gives the newer one
to its caller, which then abandons the newer one second. Its handlers leave
by `out`, because a `fail` there would have to give handle 2, which they do
not hold. -/
def failsKeepingNewest : Block :=
  .call [] [] [2]
    (.acquire 1 .out <|
     .acquire 2 (.close 1 .out .out) <|
     .fail)
    .fail
    .out

example : acceptsScript failsKeepingNewest = false := by decide
example : run [] [] (expandScript failsKeepingNewest) = .outOfOrder 1 := by decide

/-- A function that leaves by `out` owning a handle its contract does not
mention. The caller never learns of it. -/
def returnsUnannounced : Block :=
  .call [] [] [] (.acquire 1 .fail .out) .fail .out

example : acceptsScript returnsUnannounced = false := by decide
example : run [] [] (expandScript returnsUnannounced) = .leaked := by decide

/-- A function that closes a handle of its caller that it was not passed.
The caller closes it again. -/
def closesCallersHandle : Block :=
  .acquire 1 .fail <|
  .call [] [] [] (.close 1 .fail .out) .fail <|
  .close 1 .fail .out

example : acceptsScript closesCallersHandle = false := by decide
example : run [] [] (expandScript closesCallersHandle) = .misused 1 := by decide

end Proof.Calls
