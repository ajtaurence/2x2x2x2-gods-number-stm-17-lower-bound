# The 17 STM theorem

All puzzle-specific definitions needed to interpret the claim are in
[`STM17/Model.lean`](STM17/Model.lean). It imports only Mathlib. The
proposition is `GodsNumber.STM17.LowerBound` at the bottom of that file.
The Lean proof is [`GodsNumber.STM17.lower_bound`](STM17.lean).

1. **What moves.** `StickerSite` identifies one of the four stickers
   at a corner by its outward normal axis. The corner’s four signs
   give its position and the signs of its normals. `Frame.sitePerm`
   applies the same signed coordinate permutation to the position and
   normal. `Frame.proper` selects determinant-one frames.
2. **What costs one move.** A `CellTurn` chooses one of the eight
   cubical cells and a nonidentity proper frame fixing its outward
   normal. `CellTurn.perm` applies that frame to the stickers at the
   corners of the chosen cell. It fixes all other sites. Every such
   turn belongs to `moves` and costs one regardless of its angle.
3. **Which states and rotations count.** `rotations` applies proper
   frames to the entire puzzle at zero cost. `State` is the subgroup
   of sticker permutations generated from the solved state by the
   cell turns and those rotations.
4. **What the bound promises.** `STMWithin 16 g.val` would give a word
   `w` of at most 16 legal cell turns and a whole-puzzle rotation `r`
   with `w.prod = g.val * r`. `LowerBound` asserts that some reachable
   state has no such word and rotation. [`Audit.lean`](Audit.lean)
   spells this statement out in terms of `moves` and `rotations`.

So the theorem says that the diameter of the puzzle in this metric, its
God's number, is at least 17.
