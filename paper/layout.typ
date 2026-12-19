#let title = "伯努利检验功效函数的 Bernstein 系数判据与最小样本量"
#let song = ("Libertinus Serif", "Source Han Serif SC", "Noto Serif SC", "SimSun")
#let hei = ("Libertinus Serif", "Source Han Sans SC", "Noto Sans SC", "Microsoft YaHei")
#let tag(body) = text(font: hei, weight: "bold", body)

#let paper(body) = {
  set document(title: title, description: "固定样本量下无偏可估性与三类检验的比较")
  set text(font: song, size: 10.5pt, lang: "zh", region: "CN", fill: black)
  set page(
    paper: "a4", margin: (x: 28mm, top: 25mm, bottom: 25mm),
    header: context if counter(page).get().first() > 1 {
      set text(size: 9pt)
      align(center, title)
      v(3pt)
      line(length: 100%, stroke: .45pt)
    },
    footer: context align(center, text(size: 10pt, counter(page).display("1"))),
  )
  set par(justify: true, leading: 7.1pt, spacing: 7.1pt,
    first-line-indent: (amount: 2em, all: true))
  set heading(numbering: "1.1")
  show heading: set text(font: song, weight: "bold", size: 12pt)
  show heading.where(level: 1): set text(size: 14pt)
  show heading: set block(above: 15pt, below: 10pt)
  show heading.where(level: 2): set block(above: 12pt, below: 8pt)
  show math.equation.where(block: true): set block(above: 9pt, below: 9pt)
  show raw: set text(font: ("Consolas", "DejaVu Sans Mono"), size: 8.6pt)
  show bibliography: set text(size: 9.65pt, lang: "en")
  show bibliography: set par(first-line-indent: 0pt, leading: 4.8pt, spacing: 7pt, justify: false)
  body
}

#let frontmatter(abstract, keywords) = {
  align(center, text(size: 16.5pt, weight: "bold", title))
  v(15pt)
  block(inset: (x: 2em), below: 14pt)[
    #set text(size: 10pt)
    #set par(first-line-indent: 0pt, leading: 6pt, spacing: 7pt)
    #tag[摘#h(.5em)要]　#abstract

    #tag[关键词]　#keywords
  ]
}

#let claim(name, body) = block(above: 11pt, below: 9pt, breakable: false)[
  #set par(first-line-indent: 0pt)
  #tag(name)　#body
]
#let pf = tag[证明　]
#let qed = box(width: 6.5pt, height: 6.5pt, stroke: .6pt)
#let fig(path, desc, caption, note) = block(above: 10pt, below: 11pt, breakable: false)[
  #set text(size: 9.5pt)
  #set par(first-line-indent: 0pt, leading: 5pt, spacing: 5pt)
  #align(center, image("figures/" + path + ".pdf", width: 130mm, alt: desc))
  #align(center, caption)
  #v(1pt)
  #block(inset: (x: 2em))[#text(size: 9pt)[注：#note]]
]

#let tab(caption, columns, ..cells) = block(above: 10pt, below: 11pt, breakable: false)[
  #set par(first-line-indent: 0pt, leading: 5pt, spacing: 6pt)
  #set text(size: 9.5pt)
  #align(center, caption)
  #block(inset: (x: 2em))[
    #table(columns: columns, align: center + horizon, inset: (x: 3pt, y: 5pt), stroke: none,
      table.hline(stroke: .85pt), ..cells.pos(), table.hline(stroke: .85pt))
  ]
]
#let mid = table.hline(stroke: .4pt)
