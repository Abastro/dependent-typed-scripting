/-!
# Scripts as data

A script written so that Lean can check a contract for it today, before the
language of `docs/design-notes.md` exists. It keeps the two options of that
note and nothing else.

* *Handle*: a script is a tree. Each node performs one command on the outside
  world, and the reply is data that the script must take apart before it can
  go on. Lean refuses a `match` that leaves out a case, so no reply is
  dropped.
* *Assume*: what a script takes on trust about the commands is a hypothesis
  of its theorem. The theorem's statement is the ledger.

The same tree has two readings. `Script.run` is the reading that proofs are
about: a world answers each command. `Script.execute` is the reading that
runs: a handler performs each command for real.

Not modelled: loops without a bound, a command that never returns, and
anything that changes the world between two commands of the script other
than the commands themselves.
-/

namespace ScriptsInLean

/-- A script over a set of commands. `Reply command` is what the world can
answer to `command`, and `Ending` is how a run can end. -/
inductive Script (Command : Type) (Reply : Command → Type) (Ending : Type) where
  /-- End the run. -/
  | finish (ending : Ending)
  /-- Perform a command, then go on according to its reply. -/
  | perform (command : Command)
      (andThen : Reply command → Script Command Reply Ending)

/-- The outside world as proofs see it: every command gets a reply and
leaves the world in some state. A theorem about a script quantifies over
all `Tools` that satisfy its hypotheses, so the script knows nothing about
the world beyond them. -/
structure Tools (Command : Type) (Reply : Command → Type) (World : Type) where
  respond : (command : Command) → World → Reply command × World

/-- One command of a run, with the reply it got and the world it left. -/
structure Step (Command : Type) (Reply : Command → Type) (World : Type) where
  command : Command
  reply : Reply command
  after : World

variable {Command : Type} {Reply : Command → Type} {Ending World : Type}

/-- Run a script from a world. The result is how the run ended and every
step it took, first step first. -/
def Script.run (tools : Tools Command Reply World) :
    Script Command Reply Ending → World → Ending × List (Step Command Reply World)
  | .finish ending, _ => (ending, [])
  | .perform command andThen, world =>
    let answer := tools.respond command world
    let rest := (andThen answer.1).run tools answer.2
    (rest.1, ⟨command, answer.1, answer.2⟩ :: rest.2)

/-- The run performed `command` and got `reply`. -/
def Performed (steps : List (Step Command Reply World)) (command : Command)
    (reply : Reply command) : Prop :=
  ∃ after, (⟨command, reply, after⟩ : Step Command Reply World) ∈ steps

theorem Performed.first (command : Command) (reply : Reply command) (after : World)
    (steps : List (Step Command Reply World)) :
    Performed (⟨command, reply, after⟩ :: steps) command reply :=
  ⟨after, List.mem_cons_self⟩

theorem Performed.later {steps : List (Step Command Reply World)} {command : Command}
    {reply : Reply command} (step : Step Command Reply World)
    (performed : Performed steps command reply) :
    Performed (step :: steps) command reply :=
  let ⟨after, found⟩ := performed
  ⟨after, List.mem_cons_of_mem _ found⟩

/-- Execute a script for real: `handler` performs each command. That a
handler does what `Tools` says of its command is a statement about the
world, and that this function follows the tree is a statement about Lean's
compiler. Neither is proved here. -/
def Script.execute {Effect : Type → Type} [Monad Effect]
    (handler : (command : Command) → Effect (Reply command)) :
    Script Command Reply Ending → Effect Ending
  | .finish ending => pure ending
  | .perform command andThen => do
    let reply ← handler command
    (andThen reply).execute handler

end ScriptsInLean
