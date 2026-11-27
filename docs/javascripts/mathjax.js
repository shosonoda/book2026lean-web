window.MathJax = {
  loader: {
    load: ["[tex]/bussproofs"]
  },
  tex: {
    packages: {"[+]": ["bussproofs"]},
    inlineMath: [["\\(", "\\)"], ["$", "$"]],
    displayMath: [["\\[", "\\]"], ["$$", "$$"]],
    processEscapes: true,
    processEnvironments: true
  },
  options: {
    ignoreHtmlClass: "[^\\s]+",
    processHtmlClass: "arithmatex"
  }
};

document$.subscribe(() => {
  MathJax.typesetPromise();
});
