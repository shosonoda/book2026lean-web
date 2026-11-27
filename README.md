# 『実践Lean言語入門』サポートページ

書籍『実践Lean言語入門』のサポートページのリポジトリです．

- サポートページ：<https://shosonoda.github.io/book2026lean-web/>

サポートページには，本書に掲載したコード，演習問題の解答，正誤情報と，Mathlib と生成 AI の利用についての調査を掲載しています．

## コードの取得

このリポジトリは，本書のコードと演習問題の解答をまとめた Lean プロジェクトです．
Lean をインストールした計算機で，次のコマンドを実行してください．

```bash
git clone https://github.com/shosonoda/book2026lean-web.git
cd book2026lean-web
lake exe cache get
```

取得したフォルダを VS Code で開くと，各章のコードを Infoview で確かめながら読めます．

## 構成

| 場所 | 内容 |
|---|---|
| `LeanBook/basic/` | 基礎編（第 0〜7 章）のコード |
| `LeanBook/practice/` | 実践編（第 8〜15 章）のコード |
| `LeanBook/appendix/` | 付録 B のコード |
| `LeanBook/answers/` | 演習問題の解答 |
| `docs/` | サポートページの HTML |

コードは，`lean-toolchain` と `lake-manifest.json` が指定するバージョンの Lean と Mathlib で動作を確認しています．
演習問題のコードは，読者が埋める箇所を `sorry` で示しています．
そのため，`lake build` を実行すると ``declaration uses `sorry` `` という警告が出ます．

## 誤りの報告

誤りや，動かないコードを見つけたときは，このリポジトリの Issues から報告してください．

## ライセンス

コードは Apache License 2.0 で公開しています．
`LICENSE` を参照してください．
