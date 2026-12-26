# 相关工作与优先权边界

2026-12-26 复查 · [证明](proof.md) · [复核记录](validation.md)

本项目比较两个指定的三色完全图。旧边颜色固定，新边独立同分布。关注的量是新增单色三角形数的**原点矩之差**，顺序为 B 减 A。检索时也考虑顶点重编号、颜色置换、相反的差值方向、阶乘矩和分布生成函数的等价写法。

## 哪些工作最接近？

| 方向与来源 | 已有结果及与本文的关系 | 本次查阅范围 |
|---|---|---|
| [Kalbfleisch 与 Stanton (1968)](https://doi.org/10.1016/S0021-9800(68)80024-9) 和 [Laywine 与 Mayberry (1988)](https://www.sciencedirect.com/science/article/pii/0095895688900627) | 无单色三角形的三色 16 点完全图已有经典研究。后者明确给出两种非同构图的构造。本文的坐标和边表用来固定两个代表。 | 前者核对题录，后者查到期刊摘要 |
| [van Dam 与 Muzychuk，§5](https://pure.uvt.nl/ws/portalfiles/portal/1091270/37_amorphic.pdf#page=11) | 以三个 Clebsch 图组成的 16 点三类关联方案为另一种描述，文中指出有两个这样的方案。 | 索引中的原文片段 |
| [Sane 与 Wallis](https://doi.org/10.1017/S0004972700026733) 和 [Frasser (2024)](https://arxiv.org/pdf/2408.00815) | 前者讨论三色 17 点完全图中的最少单色三角形数。后者第 3 页给出达到 5 的扩点构造，且追溯到先前工作。计数的极小值与随机扩点的完整分布是不同问题。 | 前者为论文索引片段，后者查阅正文 |
| [Martin，定理 4.18 附近](https://arxiv.org/pdf/2001.02346#page=44) | 关联方案中的串并联消去、两端图的边权运算和四点完全图障碍有既有理论依据。本文用共同的交数表写出五边以内的消去，再对四点项作差。 | 正文相关段落 |
| [Parameterized Algorithms for Colored Clustering (2023)](https://ojs.aaai.org/index.php/AAAI/article/download/25560/25332#page=2) | 两端点标签均匹配原边颜色的计分属于稳定边模型。文献着重优化问题，本研究对随机赋值求矩。 | 计分定义与问题陈述 |
| [Bhattacharya、Diaconis 与 Mukherjee](https://arxiv.org/abs/1310.2336) | 随机顶点着色下单色边数的极限定理。这里还要求匹配旧边的指定颜色，且比较有限图上的精确差值。 | 摘要 |
| [张燕、任韩 (2007)，华东师范大学学报](https://xblk.ecnu.edu.cn/CN/abstract/abstract24247.shtml) | 用邻接矩阵求二色完全图单色三角形的最少数目。比较对象与颜色数不同。 | 期刊中英文摘要索引 |
| [李怀恩 (1992)，郑州大学学报](https://zzdz.cbpt.cnki.net/portal/journal/portal/client/paper/ed73e199152d2db89d3baad0efaa790f) | Ramsey 数与 Schur 数上界的国内背景文献。这里固定底图，不求阈值。 | 知网期刊页面题录与摘要 |

## 可以主张到什么程度？

经典底图、扩点思路、稳定边计分、矩与累积量关系、串并联消去都各有先例。本文给出了这两个具体代表之间的六阶差推导，包括特殊四点集数的作用、三色概率下的三个二次因子，以及可重算的证据。在本次有权查阅的资料里，未找到直接给出相同抽样模型和完整公式的先例。这个判断不构成首创性证明。若发现等价公式，应补引并重新界定贡献。

检索组合包括“三色完全图、单色三角形、临界染色、扩点、分布、矩、拉姆齐重数”，以及 K16/K17、Ramsey multiplicity、one-vertex extension、Clebsch、amorphic association schemes、stable edges、weighted homomorphisms、monochromatic triangles、sixth moment 和分数 1280/2187、1400/6561。查看了公开期刊页面、arXiv、知网可访问页面和搜索索引。部分原文受访问限制，未穷尽中外付费数据库、学位论文或不可检索的公式图片。固定配额下的 192 种构造属于另一个研究问题，不在本版优先权判断范围内。
