# How the 17-move bound is proved

The [README](README.md#the-witness) gives 17 turns that reach the witness, and
undoing them solves it. This page explains why no solution has 16 turns or
fewer.

The proof works with the inverse of the witness, called **T**. Reversing a
solution and inverting each turn solves the inverse state in the same number
of turns. So if T has no solution of at most 16 turns, neither does the witness.
[Final theorem](STM17.lean)

The argument has five steps.

1. A solution of length at most 16 would split into two halves of at most
   eight turns each, with one half equal to T times the other.
2. Symmetry lets each half be replaced by one representative of its orbit.
3. Both halves have the same *pattern*, which records where opposite
   corners and checkerboard colors go. So the search can be split into
   families of states with a common pattern.
4. Lean builds the representatives of every state within six turns, and
   proves that the list is complete.
5. In each family, a compiled search extends those representatives by up
   to two turns, and checks that no two of the resulting states differ
   by T.

Every step is an ordinary Lean proof. The kernel checks all of them except
one: a single compiled evaluation runs the finite checks of steps 3–5, and
Lean proves that its success implies the bound.

## Notation

- A **state** is a reachable arrangement of the stickers.
  [`Model.lean`](STM17/Model.lean) defines states, turns and the metric.
- A **cell** is one of the eight cubical sides of the puzzle, named I, O, R,
  L, U, D, F and B. A turn moves the eight corners of one cell.
- The **reference corner** is the corner shared by the O, L, D and B
  cells. Whole-puzzle rotations are free, so any state can be rotated to
  put that corner home. The state that results is its **normalized**
  form.
- A **frame** is one of the 384 signed permutations of the four
  coordinate axes, including reflections. For a frame f and a state x,
  **image f x** relabels x by f and then normalizes it.
- A **word** is a list of turns. Its length is its cost.

## Step 1: two halves of a short solution

A normalized state is within n turns exactly when it is a product of at
most n of the 92 turns of the I, R, U and F cells. Those are the cells that
do not contain the reference corner.
[`ReferenceTurns.lean`](STM17/ReferenceTurns.lean) lists those 92 turns and
checks that the list is complete.

Suppose T had a solution of at most 16 turns. Cut the solution after its
first eight turns and invert the second part. That gives words u and v of
at most eight turns each with **u = T · v**.
[`MeetInMiddle.lean`](STM17/MeetInMiddle.lean)

## Step 2: one representative per orbit

Relabeling by a frame, and then normalizing, preserves the number of turns
needed. Say that a set S of states *covers* the ball of radius n when every
word of at most n turns has some image in S. So S needs only one state from
each orbit.

Images respect products up to a change of frame. For any frame f there is a
frame k with

> image f (T · v) = image k T · image f v.

So if u = T · v, then applying one frame f to both sides gives two states of
S related by **some** image of T. The proof therefore compares pairs of
states of S against every image of T. The images of T under all 384 frames,
together with their inverses, are only 192 distinct states, because T is
symmetric. [`FrameReduction.lean`](STM17/FrameReduction.lean)

## Step 3: splitting into families

The **pattern** of a normalized state records two things for each corner
piece:

- whether its current position has the same checkerboard color as the
  reference corner's position; and
- which other piece is currently at the opposite position.

T sends opposite corners to opposite corners and keeps every corner on its
checkerboard color. Every image of T has the same property, so multiplying
by an image of T does not change the pattern. Hence the two halves u and
T · v of a solution have the same pattern.

Frames act on patterns by relabeling the corners. For each state, choose a
frame that makes its pattern *canonical*, the one with the least numerical
code in its orbit. The states with a given canonical pattern form a
**family**. The search compares states only within a family. A state can
reach a canonical pattern through several frames, and every such frame is
kept.

In the Lean search files, `Cell` means a family. The name refers to a cell of
this partition of the states, not to a side of the puzzle. For example,
`CellCatalog` is the list of families and `cellPass` searches one family. In
[`Model.lean`](STM17/Model.lean) and [`Geometry/`](STM17/Geometry), a cell is
always a side of the puzzle.

The compiled enumerator lists 190,707 canonical patterns in 58 color classes.
The theorem `catalog_complete` proves that the canonical pattern of every
normalized state is on that list.
[`Antipodal.lean`](STM17/Antipodal.lean) ·
[`CellEnumeration.lean`](STM17/CellEnumeration.lean) ·
[`CellCatalog.lean`](STM17/CellCatalog.lean)

## Step 4: every state within six turns

Each half has at most eight turns, written as a **parent** of at most six
turns followed by a **tail** of at most two. The parents are one
representative of each orbit within six turns. Lean builds them one turn
at a time:

| Turns | Orbits, cumulative |
|---:|---:|
| 0 | 1 |
| 1 | 5 |
| 2 | 66 |
| 3 | 1,637 |
| 4 | 69,520 |
| 5 | 3,885,980 |
| 6 | 233,003,537 |

The code that proposes each layer is not trusted. After each layer, a
proved check confirms that for every stored parent p and every turn z, some
image of p · z is in the next layer. The theorem `climb_covers` turns these
checks into coverage of the ball. If a state were missing, the check would
fail and the build would stop.
[`PairKernel.lean`](STM17/PairKernel.lean) ·
[`PairSearch.lean`](STM17/PairSearch.lean)

## Step 5: the search in each family

For one family, a **record** is an image of a parent times a tail that lies
in the family. Every half of at most eight turns has a record in its family. The
search must show that no record equals an image of T times another record.

**Keys.** Every record gets a 128-bit key with two parts:

- The **high word** holds quantities that no image of T changes, plus one
  bit that every image of T flips. So if two records differ by an image of
  T, their high words differ in exactly that bit.
- The **low word** holds, for each of the eight pairs of opposite corners,
  the position and orientation of one member. Precomputed masks say which
  images of T are consistent with each pair.

**Comparing records.** Two records can differ by an image of T only if their
high words differ in just the special bit and the masks of all eight pairs
share an image of T. The search sorts the records into bins by a hash of the
high word, ignoring the special bit, and looks for such pairs within each bin.
Most bins need one hash table. Where many records share a high word, the search
first drops duplicates, and then uses the masks to look up the few records that
could match instead of comparing every pair.

The comparison fails if it finds a possible match, even one that is not real,
or if a table fills up. So success proves that no two records differ by an
image of T.

**Hints.** Precomputed hints speed up the search, for example by naming the
family of a parent after a tail. The search confirms each hint before using
it, so a wrong hint can only make the check fail. The order in which the
families are searched affects only time and memory. The proof uses only that
every family is searched.

Lean proves four facts about this step:

1. a successful comparison means that no two keys are related by an image
   of T;
2. a record and its multiple by an image of T have related keys;
3. the computed key is the key of the state the record represents; and
4. every record of the family is generated.

## Putting it together

`exclusion_of_attempts` combines the steps. The call
`attempt 6 2 …` checks the lookup tables against the turn and frame
definitions. It builds and checks the ball within six turns, checks that the
list of families is complete, and searches every family. If it returns `true`,
then T is not within (6 + 2) + (6 + 2) = 16 turns.
[`SearchResult.lean`](STM17/SearchResult.lean) evaluates it with
`native_decide`. [`Audit.lean`](Audit.lean) confirms that this is the only
step that is not checked by the kernel.
[Trust assumptions](README.md#what-you-need-to-trust)
