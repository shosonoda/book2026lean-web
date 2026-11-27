/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda
-/
/-
# 第 15 章　演習問題の解答

第 15 章「AI と進める形式化の実際」の演習問題の解答例です．
この章の演習の多くは，手元の環境で試す問題です．
ここでは，確かめるべき点を示します．

**演習 15.1**　依存する公理は，標準的な 3 つの公理です．
-/
import LeanBook.practice.chapter14

namespace Chapter15.Answers

/-- info: 'Chapter14.variance_sampleMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chapter14.variance_sampleMean

/-
**演習 15.2**　`simp? [hm]` は，次の提案を表示します．

```text title="出力"
Try this:
  [apply] simp only [hm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
```

もとの一覧と同じです．
`hm` は定理ではなく仮定なので，`simp?` に明示的に渡す必要があります．
`hm` を渡さずに `simp?` とだけ書くと，「`simp` made no progress」というエラーになります．

**演習 15.3**　定理の選び方によって，結果は異なります．
3 つの方法で同じ定理が見つかるとは限りません．
命名規則による推測は，名前の付け方を知っている定理に強く，Loogle は結論の形が分かっている定理に強く，LeanSearch は名前も形も分からない定理に使えます．
AI が挙げた名前は，`#check` で存在を確かめてください．

**演習 15.4**　`lake new 名前 math` で作ったプロジェクトには，CI の設定ファイルが含まれています．
リポジトリを GitHub に公開すると，変更のたびにビルドが実行されます．
リポジトリの「Actions」のページで，ビルドが成功したことを確かめます．
`lake-manifest.json` をリポジトリに含め忘れると，CI が取得する Mathlib のバージョンが手元と食い違うことがあります．

**演習 15.5**　説明文書には，Lean の主張をそのまま引用し，その下に日本語の説明を書きます．
点検では，日本語の説明のほうを，Lean の主張に合わせて直します．
説明は検査されないので，主張を書き換えたときには，説明も忘れずに書き換えます．

**演習 15.6**　結果は，使う AI と問題によって異なります．
やり取りの回数とあわせて，エラーの原因も記録してください．
定理の名前の誤りは Lean のエラーメッセージですぐに直りますが，証明の方針の誤りは直るまでに回数がかかります．
-/

end Chapter15.Answers
