/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda
-/

-- 『実践 Lean 言語入門』第 0 章　導入
-- 本書に掲載したコードです．
-- `sorry` は演習問題で読者が埋める箇所です．
-- 解答例は LeanBook/answers/ にあります．

-- ## 0.1　AI 数学と Lean

-- ### 最初の例：6 は偶数である

import Mathlib
set_option linter.missingDocs false

namespace Chapter00

/-- 定義：自然数 `n` が偶数であるとは，`n = 2 * k` を満たす自然数 `k` が存在することをいう． -/
def IsEven (n : ℕ) : Prop :=
  ∃ k : ℕ, n = 2 * k

/-- 定理：6 は偶数である． -/
theorem six_is_even : IsEven 6 := by
  -- 6 = 2 * 3 が成り立つ．
  have six_eq : 6 = 2 * 3 := by norm_num
  -- したがって，k = 3 が求める自然数である．
  exact ⟨3, six_eq⟩

-- ### 検査が保証する範囲

example : (1 : ℝ) / 0 = 0 := by
  simp

-- ## 0.2　形式証明の考え方

-- ### 数学の文章と Lean のプログラム

theorem six_is_even' : IsEven 6 :=
  ⟨3, rfl⟩

example (P Q : Prop) : P ∧ Q → Q ∧ P :=
  fun h => ⟨h.2, h.1⟩

-- ## 演習問題

theorem eight_is_even : IsEven 8 := by
  sorry

example (P Q : Prop) : P ∧ Q → P :=
  sorry

end Chapter00
