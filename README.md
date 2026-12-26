# 两种三色 Ramsey 底图，为什么到第六阶矩才分开？

**汪成浩** · [English](README.en.md) · [六次差分证明](lean/parity/README.md) · [四点模式证明](proof.md) · [实验复核](validation.md) · [相关工作](literature.md)

给两张没有单色三角形的 16 点三色完全图 A、B 各加一个新点。把 16 条新边独立地按相同的红、绿、蓝概率涂色，记新增单色三角形数为 $N$。

取红、绿、蓝概率分别为 $1/2,1/3,1/6$ 时，两图在 **21 个取值** 上的概率不同。逐档比较能看到差别，把这些概率分别乘上 $N$ 到 $N^5$ 再求和，差别却全部抵消。

![两图新增单色三角形数的概率差，单位为百分点](difference.png)

## 第六阶看见了什么？

**v1.1 新增完整的 Lean 直接证明。** 四组旧点之间恰有六对组间边。适当地重排一组中的四个随机标签，可以同时交换两对组间边的颜色规则。五次换元后，两图的期望差化为六次有限差分，前五阶幂因此全部消失。第六阶留下六个得分差的乘积。由四组的独立性，只需求每组的三阶中心矩。详见[推导及复核说明](lean/parity/README.md)和[最终定理](lean/parity/PureMoment.lean)。

另一条推导从小图消去出发。

对这里的两张底图，计算矩时出现的小图可利用共同的度数与两步交数逐次消去低度顶点。剩下的非空简单图若最小度至少为 3，至少要有 6 条边。恰好 6 条边时，只可能是四点完全图。

在四点完全图里，若每一点都接触三种颜色，就把这四个点计为一组。A 有 20 组，B 有 4 组。[证明稿](proof.md) 解释了为什么它们的差会进入系数 $6! (20-4) = 11520$。

对非负概率 $r+g+b=1$，记 $\Delta_k=E_B[N^k]-E_A[N^k]$。这两张指定底图满足

$$
\Delta_1=\cdots=\Delta_5=0,\qquad
\Delta_6=11520(rgb)^2 Q_r Q_g Q_b,
$$

$$
Q_r=(1-2r)^2+2gb,\quad Q_g=(1-2g)^2+2br,\quad Q_b=(1-2b)^2+2rg.
$$

三种概率都为正时，六阶差严格为正。某种概率为零时，六阶差也为零。这里不讨论固定颜色配额或任意其他底图。

## 快速复核

在仓库根目录使用 Python 3.10 或更新版本。快速检查只用标准库，读取已保存的分布，无需重新枚举。

```sh
python verify.py
python audit.py
```

| 红、绿、蓝概率 | 分布列 | 前五阶差 | 第六阶差 B − A |
|---|---|---|---|
| 1/2、1/3、1/6 | weighted | 全为 0 | 1400/6561 |
| 1/3、1/3、1/3 | unweighted | 全为 0 | 1280/2187 |

脚本检查 [120 条旧边](experiment/input/edges.csv)、各色度数、单色三角形和特殊四点集，再读 [A 分布](experiment/results/direct/A_distribution.csv)、[B 分布](experiment/results/direct/B_distribution.csv) 和[矩表](experiment/results/direct/moment_table.csv)。加权分布的总质量为 $6^{16}$，六阶分子差为 601,974,374,400。脚本还用二项式系数复核幂和。两种复核共用同一份分布，无法独立排除计分程序的错误。

## 研究材料与验证范围

- [实验代码](experiment/source/recompute.py) 来自 Open-Science Day1，保留原枚举函数，移除了含预填测试值的报告生成部分。每张图需要遍历 43,046,721 种赋值。可选运行 `python experiment/source/recompute.py`，输出写入新建的临时目录，按 CSV 数据行与存档比对。这次保留赛期结果，另用不同算法重新计数。
- [Lean 4 直接证明](lean/parity/README.md) 使用 Lean 4.26.0。在仓库根目录运行 `python lean/parity/check.py`，从空目录构建并核查七个[公理报告](lean/parity/check.log)。新证明与旧路线共用加权矩定义，不依赖全赋值计数。前五阶相等、六阶公式、边界相等和内部严格分离已连通。
- [Lean 4 计数证明](lean/full/README.zh.md) 使用 Lean 4.26.0。在 `lean/full` 下执行 `lake build Ramsey`。已有[构建记录](lean/full/check.log)覆盖一般概率公式、正性和边界。有限计数证书使用 `native_decide`，依赖原生编译器。
- [原四点模式路线的部分形式化](lean/analytic/PURE.zh.md) 与主验证分别构建。使用同一 Lean 版本，在 `lean/analytic` 下用 PowerShell 执行 `./check-pure.ps1`。已有[记录](lean/analytic/Analytic.out)覆盖部分关键引理。从具体图推出模式约束、完整小图消去、矩展开到四点收缩及其重数仍需人工核对。
- [独立枚举](crosscheck.py) 于 2026 年 12 月 26 日在本地完成。按顶点递归扫描，每图覆盖全部赋值，与赛期两个分布的 484 个数据项完全一致。可在根目录执行 `python crosscheck.py scratch-full`，输出目录必须尚不存在。
- [实测记录](evidence/tests.json)包括 774 个小图赋值对照以及交换权重、反转差值、漏计赋值三种故障。三项均被检出并在恢复后回到基线。原始脚本的预填标记不计作测试通过。
- [自动验证](.github/workflows/verify.yml)在推送和拉取请求时运行 Lean 直接证明、存档、故障注入与四点代数检查，手动触发时追加完整递归计数。

## 来源与贡献

本仓库整理自 AIPOCH Open-Science Sprint 2026 学术研究项目。经典染色及构图参考 [Kalbfleisch 与 Stanton](https://doi.org/10.1016/S0021-9800(68)80024-9) 和 [Laywine 与 Mayberry](https://www.sciencedirect.com/science/article/pii/0095895688900627)。更多背景见[证明稿末尾](proof.md)。本研究聚焦于两图随机扩点后的矩差与因式分解。稿件尚未经过外部同行评审，未主张全球首创。

参赛者确定问题与核验要求。Open-Science 执行赛期计数，Codex 辅助推导、形式化、代码审查和归档复核。仓库收录研究材料，省略了个人报名信息和平台会话。

## 引用与许可

[引用元数据](CITATION.cff) · 代码采用 [MIT](LICENSE-MIT)，原创文稿、图表和数据采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。详见[许可范围](LICENSE.md)。
