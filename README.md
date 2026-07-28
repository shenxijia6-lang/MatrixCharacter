# MatrixCharacter

本项目使用 Lean 4 和 mathlib，形式化验证一道关于复矩阵乘法函数的线性代数习题。

## 问题

设

$$
f:M_n(\mathbb C)\to\mathbb C
$$

是非零且不恒等于 $1$ 的函数，并满足

$$
f(AB)=f(A)f(B)
\qquad
(\forall A,B\in M_n(\mathbb C)).
$$

项目将纸笔证明分为七部分，最终目标是证明存在乘法函数
$\widetilde f:\mathbb C\to\mathbb C$，使得

$$
f(A)=\widetilde f(\det A).
$$

当前完成第（1）、（2）问。

## 本地环境

- Lean：4.32.1
- 构建工具：Lake
- 数学库：mathlib 4.32.1

检查整个项目：

```sh
lake build
```

单独检查某个证明文件：

```sh
lake env lean MatrixCharacter/Part1.lean
lake env lean MatrixCharacter/Part2.lean
```

### 在 VS Code 中预览公式

README 的数学公式使用 Markdown 支持的 `$...$`（行内公式）和
`$$...$$`（独立公式）语法。Markdown 源码编辑页面只显示原始标记，
需要打开预览页面才能看到渲染后的公式：

- 按 `Cmd + Shift + V`：打开 Markdown Preview；
- 依次按 `Cmd + K`、`V`：在编辑器右侧打开并排预览。

## 文件结构

```text
MatrixCharacter/
├── MatrixCharacter.lean          # 库入口，导入当前最后一部分
└── MatrixCharacter/
    ├── Def.lean                  # 公共类型和题设
    ├── Part1.lean                # 第（1）问
    └── Part2.lean                # 第（2）问
```

模块按依赖顺序导入：

```text
Def.lean ← Part1.lean ← Part2.lean ← MatrixCharacter.lean
```

因此 `Part2.lean` 导入 `Part1.lean` 后，也能使用 `Def.lean` 中的定义。
`variable` 声明只在当前文件中有效，所以每个证明文件仍需重新声明
`n` 和 `f`。

## Day 1：项目环境、定义与第（1）问

### 项目准备

- 建立独立的 `MatrixCharacter` Lake 项目；
- 配置与 Lean 4.32.1 匹配的 mathlib；
- 学习 `lake update`、`lake exe cache get` 和 `lake build`；
- 将公共定义与各问证明拆分为不同模块。

### 公共定义

在 `Def.lean` 中，用

```lean
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
```

表示 $M_n(\mathbb C)$。其中 `Fin n` 是包含 $n$ 个元素的有限指标
类型，因此 `Mat n` 是 $n\times n$ 的复矩阵。

乘法性定义为：

```lean
def IsMultiplicative (f : Mat n → ℂ) : Prop :=
  ∀ A B : Mat n, f (A * B) = f A * f B
```

### 第（1）问

`Part1.lean` 已证明：

```lean
theorem map_one_eq_one ...
```

即当 $f$ 非零时，

$$
f(I_n)=1.
$$

证明选取满足 $f(A)\ne0$ 的矩阵 $A$，再由

$$
f(A)=f(AI_n)=f(A)f(I_n)
$$

使用 `mul_left_cancel₀` 消去非零因子 $f(A)$。

同时证明：

```lean
theorem map_zero_eq_zero ...
```

即当 $f$ 不恒等于 $1$ 时，

$$
f(0)=0.
$$

证明选取满足 $f(A)\ne1$ 的矩阵 $A$。若 $f(0)\ne0$，则

$$
f(0)=f(0A)=f(0)f(A)
$$

可消去 $f(0)$，推出 $f(A)=1$，产生矛盾。

### Day 1 使用的 Lean 技术

- `namespace`：组织项目中的名称；
- `abbrev`、`def`：定义矩阵缩写与数学谓词；
- `variable`：声明当前证明中的公共变量；
- `obtain`：从存在量词中取出对象和证明；
- `have`：建立局部中间结论；
- `simp only`：使用指定规则化简；
- `apply`：反向应用定理；
- `calc`：书写等式计算链；
- `by_contra`：使用反证法；
- `mul_left_cancel₀`：消去非零乘法因子。

## Day 2：可逆矩阵

### 第（2）问

`Part2.lean` 已证明：

```lean
theorem map_ne_zero_of_isUnit ...
```

即若矩阵 $A$ 可逆，则

$$
f(A)\ne0.
$$

这里使用 mathlib 的

```lean
IsUnit A
```

表示矩阵 `A` 是矩阵乘法幺半群中的可逆元素。

从 `hA : IsUnit A` 可以取出单位群元素

```lean
u : (Mat n)ˣ
```

其中 `↑u : Mat n` 是它对应的普通矩阵，`u⁻¹` 是其逆元。由第（1）
问和乘法性，

$$
1=f(I_n)=f(uu^{-1})=f(u)f(u^{-1}).
$$

若假设 $f(u)=0$，右边便等于 $0$，从而得到 $1=0$ 的矛盾。

### Day 2 使用的 Lean 技术

- `import MatrixCharacter.Part1`：调用前一文件中的定理；
- `IsUnit A`：表达乘法可逆性；
- `obtain ⟨u, rfl⟩ := hA`：取出单位群元素并替换原矩阵；
- `↑u`：将单位群元素强制转换为普通矩阵；
- `u⁻¹`：单位群中的逆元；
- `map_one_eq_one f hmul hnonzero`：跨文件调用第（1）问；
- `rw [...] at hprod`：在已有等式中依次重写；
- `one_ne_zero`：排除 $1=0$。

## 当前验证状态

- 第（1）问：完成；
- 第（2）问：完成；
- Lean Problems：0 errors，0 warnings；
- 所有现有证明均未使用 `sorry`、`admit` 或额外公理。

## 下一步

Day 3 将处理：

1. 幂零矩阵 $X$ 满足 $f(X)=0$；
2. 奇异矩阵 $A$ 满足 $f(A)=0$；
3. 第（4）问所需的子空间与线性自同构引理。
