/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda
-/
/-
# 第 9 章　演習問題の解答

第 9 章「数を定義する」の演習問題の解答例です．

**演習 9.1**　`n` についての帰納法を使います．
`Nat.add_succ` は，足し算の定義 $a + (n + 1) = (a + n) + 1$ を述べる定理です．
最後の等式は，同じ定義から `rfl` で示せます．
-/
import LeanBook.practice.chapter09

namespace Chapter09.Answers

example (m n : ℕ) : (m + 1) + n = (m + n) + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc (m + 1) + (n + 1) = ((m + 1) + n) + 1 := Nat.add_succ (m + 1) n
      _ = ((m + n) + 1) + 1 := by rw [ih]
      _ = (m + (n + 1)) + 1 := rfl

/-
**演習 9.2**　$n = 0$ のとき成り立ちません．
自然数の引き算では $0 - 1 = 0$ なので，左辺は $1$ になります．
-/

example : (0 : ℕ) - 1 + 1 ≠ 0 := by
  decide

/-
仮定 $1 \le n$ を加えれば成り立ちます．
-/

example (n : ℕ) (h : 1 ≤ n) : n - 1 + 1 = n :=
  Nat.sub_add_cancel h

/-
**演習 9.3**　整数の割り算は，余りが 0 以上になるように定義されています．
$-7 = 3 \times (-3) + 2$ なので，商は $-3$，余りは $2$ です．
有理数の割り算は既約分数を返します．
-/

/-- info: -3 -/
#guard_msgs in
#eval (-7 : ℤ) / 3
/-- info: 2 -/
#guard_msgs in
#eval (-7 : ℤ) % 3
/-- info: 5 / 2 -/
#guard_msgs in
#eval (10 : ℚ) / 4

/-
**演習 9.4**　`T` は $0$ を要素にもつので，空ではありません．
`T` のどの要素も $1$ より小さいので，$1$ は上界です．
-/

example : T.Nonempty :=
  ⟨0, (by norm_num : (0 : ℝ) < 1)⟩

example : BddAbove T :=
  ⟨1, fun _ hx => le_of_lt hx⟩

/-
**演習 9.5**　`csSup_le` は，「空でない集合のどの要素も `a` 以下ならば，上限も `a` 以下である」という定理です．
-/

example : sSup T ≤ 1 := by
  apply csSup_le
  · exact ⟨0, (by norm_num : (0 : ℝ) < 1)⟩
  · intro x hx
    exact le_of_lt hx

/-
上限がちょうど $1$ であることを示します．
上限が $1$ より小さいと仮定します．
上限と $1$ の中点は $1$ より小さいので，`T` に属します．
一方，中点は上限より大きいので，上限が上界であることに反します．
-/

example : sSup T = 1 := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨0, (by norm_num : (0 : ℝ) < 1)⟩
    · intro x hx
      exact le_of_lt hx
  · by_contra h
    have h' : sSup T < 1 := lt_of_not_ge h
    have hmem : (sSup T + 1) / 2 < 1 := by linarith
    have hle : (sSup T + 1) / 2 ≤ sSup T :=
      le_csSup ⟨1, fun _ hx => le_of_lt hx⟩ hmem
    linarith

/-
**演習 9.6**　`push_cast` で型強制を内側へ移すと，両辺は同じ式になります．
左辺では，自然数として $mn + 1$ を計算した結果の全体に，型強制が 1 つ付いています．
右辺では，`m` と `n` のそれぞれに型強制が付いています．
-/

example (m n : ℕ) : ((m * n + 1 : ℕ) : ℝ) = (m : ℝ) * n + 1 := by
  push_cast
  ring

end Chapter09.Answers
