# MatrixCharacter

这是一个 Lean 4 + mathlib 学习项目，形式化验证一道关于复矩阵乘法函数的
线性代数习题。

## 题目与最终结论

设 \(n>0\)，并设

$$
f:M_n(\mathbb C)\to\mathbb C
$$

满足

$$
f(AB)=f(A)f(B)
\qquad
(\forall A,B\in M_n(\mathbb C)).
$$

题目还假设 \(f\) 非零且不恒等于 \(1\)。项目依次形式化以下结论：

1. \(f(I_n)=1\)，且 \(f(0)=0\)；
2. 若 \(A\) 可逆，则 \(f(A)\ne0\)；
3. 若 \(A\) 不可逆，则 \(f(A)=0\)；
4. 对任意两个非零真子空间 \(V_1,V_2\subset\mathbb C^n\)，存在
   线性自同构 \(\varphi\)，使
   \(\varphi(V_1)\cap V_2\ne\{0\}\)；
5. 存在乘法函数 \(\widetilde f:\mathbb C\to\mathbb C\)，使对角矩阵满足

   $$
   f(\operatorname{diag}(a_1,\ldots,a_n))
   =\widetilde f\!\left(\prod_i a_i\right);
   $$

6. 上三角矩阵满足相同公式；
7. 对任意 \(A\in M_n(\mathbb C)\)，

   $$
   \boxed{f(A)=\widetilde f(\det A)}.
   $$

Lean 中的最终存在性定理是
`MatrixChar.exists_scalarCharacter_map_eq_det`，显式公式是
`MatrixChar.final_formula`。

## 环境

- Lean 4.32.1
- mathlib 4.32.1
- Lake

首次取得依赖与预编译缓存：

```sh
lake update
lake exe cache get
```

检查整个项目：

```sh
lake build
```

单独检查某一部分，例如：

```sh
lake env lean MatrixCharacter/Part5.lean
```

运行示例入口：

```sh
lake exe matrixcharacter
```

## 文件结构

```text
MatrixCharacter/
├── lakefile.toml
├── lean-toolchain
├── MatrixCharacter.lean       # 库入口，导入 Part7
├── Main.lean                  # 可执行入口
└── MatrixCharacter/
    ├── Def.lean               # Mat 与 IsMultiplicative
    ├── Part1.lean             # f(1)=1 与 f(0)=0
    ├── Part2.lean             # 可逆矩阵的函数值非零
    ├── RankBlock.lean         # 第（3）问使用的秩标准形辅助分解
    ├── Part3.lean             # 不可逆矩阵的函数值为零
    ├── Part4.lean             # 子空间与线性自同构
    ├── Part5.lean             # 标量函数及对角矩阵公式
    ├── Part6.lean             # 初等矩阵、上三角矩阵与一般约化
    └── Part7.lean             # 最终存在性定理和显式公式
```

主要依赖链为

```text
Def ← Part1 ← Part2 ← RankBlock ← Part3 ← Part4
    ← Part5 ← Part6 ← Part7 ← MatrixCharacter.lean
```

Lean 中跨文件使用定义或定理依靠 `import`。例如 `Part7.lean` 导入
`Part6.lean` 后，会递归获得前面所有模块中已经导出的名称。另一方面，
各文件中的局部 `variable` 不会自动传到下一个文件，因此每个模块仍会声明自己
需要的 `n`、`f` 与假设。

## 形式化设计

### 公共定义

`Def.lean` 用有限类型 `Fin n` 作为行列指标：

```lean
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def IsMultiplicative (f : Mat n → ℂ) : Prop :=
  ∀ A B : Mat n, f (A * B) = f A * f B
```

这与纸笔记号 \(M_n(\mathbb C)\) 直接对应。

### 第（1）—（2）问

`Part1.lean` 从一个满足 \(f(A)\ne0\) 的矩阵出发，在
\(f(AI)=f(A)f(I)\) 中消去 \(f(A)\)，得到 \(f(I)=1\)。
类似地，若 \(f(0)\ne0\)，则由 \(f(0A)=f(0)f(A)\) 可推出所有
\(f(A)=1\)，与“不恒为 \(1\)”矛盾。

`Part2.lean` 将可逆性写成 `IsUnit A`。若 \(A^{-1}\) 存在，则

$$
1=f(I)=f(AA^{-1})=f(A)f(A^{-1}),
$$

所以 \(f(A)\ne0\)。

### 第（3）问

`Part3.lean` 先证明幂零矩阵在 \(f\) 下取值为零。随后调用 mathlib 的
秩标准形，把不可逆矩阵经过左右可逆矩阵相乘化为
\(\operatorname{diag}(I_r,0)\)。

`RankBlock.lean` 补充证明这个秩块可以写成

$$
\operatorname{diag}(I_r,0)=NT,
$$

其中 \(N\) 幂零。于是其函数值为零，再消去左右可逆因子的非零函数值，
得到不可逆矩阵 \(A\) 满足 \(f(A)=0\)。

这一辅助文件是全项目最技术化的部分：它构造有限指标上的偏等价并把它转成
幂零矩阵。阅读项目时可以先把
`rankBlock_exists_nilpotent_factor_fintype` 当作已验证接口。

### 第（4）问

从 \(V_1,V_2\) 中分别选择非零向量 \(x,y\)。mathlib 已证明有限维复向量
空间的连续线性自同构群在非零向量上具有传递性，因此存在
\(\varphi(x)=y\)。于是

$$
y\in\varphi(V_1)\cap V_2,\qquad y\ne0.
$$

题目中的“真子空间”条件被保留在定理接口中；本结论实际上只使用两个子空间
非零。

### 第（5）问

令 `coordinateDiagonal i a` 表示只在第 \(i\) 个对角位置放置 \(a\)，
其余对角元均为 \(1\) 的矩阵。固定第一个坐标并定义

```lean
def scalarCharacter (f : Mat n → ℂ) (hn : 0 < n) (a : ℂ) : ℂ :=
  f (coordinateDiagonal ⟨0, hn⟩ a)
```

交换矩阵的共轭说明把 \(a\) 放在任意对角位置所得的 \(f\) 值相同。
再把一般对角矩阵写成这些单坐标对角矩阵的乘积，即得

```lean
map_diagonal_eq_scalarCharacter_prod
```

以及 `scalarCharacter_mul`。

### 第（6）—（7）问

形式化证明在这里采用 mathlib 中更适合机械验证的“初等矩阵约化”，而不是
重建纸笔证明中的 Schur 分解。

对初等矩阵

$$
T_{ij}(c)=I+cE_{ij}\qquad(i\ne j),
$$

有 \(T_{ij}(c)^2=T_{ij}(2c)\)，而 \(T_{ij}(2c)\) 又与
\(T_{ij}(c)\) 相似。乘法性和相似不变性给出

$$
f(T_{ij}(c))^2=f(T_{ij}(c)).
$$

该矩阵可逆，所以第（2）问排除函数值为零，最终
\(f(T_{ij}(c))=1\)。

mathlib 的
`Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec`
证明任意有限方阵都能写成

$$
A=LDR,
$$

其中 \(L,R\) 是有限个上述初等矩阵的乘积，\(D\) 为对角矩阵。因此
\(f(L)=f(R)=1\)，并且

$$
f(A)=f(D)
 =\widetilde f(\det D)
 =\widetilde f(\det A).
$$

这个一般约化定理先在 `Part6.lean` 中证明；第（6）问再使用 mathlib 的
上三角行列式公式得到所需特例。`Part7.lean` 把结果整理为题目要求的
“存在 \(\widetilde f\)”形式，并由第（3）问补上
\(\widetilde f(0)=0\)。

## 重要假设与边界

- 第（5）—（7）问显式要求 `hn : 0 < n`，因为定义
  `scalarCharacter` 时需要选择一个对角坐标。这符合通常约定
  \(M_n(\mathbb C)\) 中 \(n\ge1\)。
- 已验证的是这道固定数学命题，不是一个数值矩阵算法。
- 项目没有使用 `sorry`、`admit` 或自定义未证明公理。
- `RankBlock.lean` 虽然较长，但参与正常编译，不是外部证书或假设。

## VS Code 中预览公式

README 使用 `$...$` 与 `$$...$$` 书写数学公式。源码编辑页只显示原始标记：

- `Cmd + Shift + V`：打开 Markdown Preview；
- 依次按 `Cmd + K`、`V`：在右侧打开并排预览。

如果 Lean 提示导入已过期，可在命令面板运行 **Lean 4: Restart File**，
或在终端重新执行 `lake build`。
