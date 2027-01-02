# Lean 4 + Mathlib 安装教程（Windows · 上海交通大学镜像版）

> **适用系统**：Windows 10 / 11（64 位）
> **目标版本**：Lean `v4.36.0` + Mathlib `v4.36.0`（稳定版，二者**必须严格匹配**）
> **网络方案**：Lean 工具链与 Mathlib 依赖走上海交通大学开源镜像站（`mirror.sjtu.edu.cn`），绕开 GitHub 直连不稳定、被重置的问题
> **实测环境**：Windows + Git Bash + PowerShell，2026 年 12 月实测通过（`import Mathlib` 成功，`lake build` 全绿）

---

## 目录

- [0. 先搞清楚整体流程](#0-先搞清楚整体流程)
- [1. 安装 Git](#1-安装-git)
- [2. 安装 VSCode](#2-安装-vscode)
- [3. 安装 Lean 4 工具链（上交镜像）](#3-安装-lean-4-工具链上交镜像)
- [4. 获取 Mathlib 源码（上交镜像）](#4-获取-mathlib-源码上交镜像)
- [5. 创建项目并接入 Mathlib](#5-创建项目并接入-mathlib)
- [6. 拉取预编译缓存（关键步骤）](#6-拉取预编译缓存关键步骤)
- [7. 配置 VSCode 的 Lean 扩展与 Infoview](#7-配置-vscode-的-lean-扩展与-infoview)
- [8. 最终验证](#8-最终验证)
- [9. 常见坑与排查（实测踩过的）](#9-常见坑与排查实测踩过的)
- [10. 附录：命令与地址速查](#10-附录命令与地址速查)

---

## 0. 先搞清楚整体流程

整套环境分三层，从下到上依次装：

```
┌─────────────────────────────────────────────┐
│  第 7 层  VSCode + leanprover.lean4 扩展      │  ← 写代码、看 Infoview
├─────────────────────────────────────────────┤
│  第 6 层  预编译缓存 (~/.cache/mathlib)       │  ← 省去 1~2 小时编译
├─────────────────────────────────────────────┤
│  第 5 层  Mathlib 源码 + 依赖包               │  ← 上交镜像克隆
├─────────────────────────────────────────────┤
│  第 4 层  Lean 4 / Lake 工具链 (v4.36.0)      │  ← 上交镜像下载 zip
├─────────────────────────────────────────────┤
│  第 3 层  Git + VSCode 本体                   │  ← 基础工具
└─────────────────────────────────────────────┘
```

### 推荐的目录规划

为了用**相对路径**引入 Mathlib（完全不依赖网络，也不受 GitHub 抖动影响），建议把 Mathlib 源码和你的项目放在同一个父目录下。下文统一用 `C:\Users\<用户名>\lean4\` 举例（本机用户名为 `user`，请按实际替换）：

```
C:\Users\<用户名>\lean4\
├── mathlib4\          ← 第 4 步克隆的 Mathlib 源码
└── myproject\         ← 第 5 步创建的你自己的 Lean 项目
                         （项目里 lakefile.lean 写 require mathlib from "../mathlib4"）
```

### 为什么要锁死 v4.36.0

Mathlib 对 Lean 内核版本极其敏感，**版本不匹配会直接编译失败**。`v4.37.0-rc1` / `v4.37.0-rc2` 都是预发布版，不要和 Mathlib `v4.36.0` 混用。全链条（工具链、Mathlib、lean-toolchain 文件）都统一到 `v4.36.0`。

---

## 1. 安装 Git

Git 用于克隆 Mathlib 及其依赖仓库。

### 下载

任选其一（推荐清华镜像，国内速度快）：

- **清华镜像（推荐）**：打开 <https://mirrors.tuna.tsinghua.edu.cn/github-release/git-for-windows/git/LatestRelease/>，下载最新的 `Git-2.xx.x-64-bit.exe`
- **官网**：<https://git-scm.com/download/win>

> 注：上交镜像虽然有 `github-release/git-for-windows/git/` 目录，但实测未同步安装包文件，故 git 本体建议走清华镜像或官网；**真正需要走上交镜像的是第 3、4 步的 Lean 工具链和 Mathlib**。

### 安装

双击安装包，一路 `Next` 即可，注意两点：

1. 保持 **"Add Git to PATH"** 勾选（默认已勾选），这样命令行才能直接调用 `git`
2. 默认编辑器保持默认即可

### 验证

打开 **PowerShell** 或 **Git Bash**，执行：

```bash
git --version
```

输出类似 `git version 2.56.1.windows.1` 即成功。

---

## 2. 安装 VSCode

- **官网直链（64 位用户版）**：<https://code.visualstudio.com/sha/download?build=stable&os=win32-x64-user>
- 或者打开 <https://code.visualstudio.com/> 点 "Download for Windows"

双击安装，一路 `Next`。建议勾选：

- **"Add 'code' to PATH"**（方便命令行调用）
- **"Open with Code"**（右键菜单快速打开）

装完先不用启动，等第 7 步再配置扩展。

---

## 3. 安装 Lean 4 工具链（上交镜像）

### 3.1 为什么不用 elan 自动安装

正常情况下 `elan`（Lean 版本管理器）会自动从 `api.github.com` 下载工具链，但国内该域名经常连不上、卡死。所以采用**手动下载 zip + 放进 elan 工具链目录**的方式，效果与自动安装完全一致，且稳定快速。

### 3.2 下载工具链 zip（上交镜像，关键！）

**正确地址**（约 849 MB，实测约 2.6 MB/s）：

```
https://mirror.sjtu.edu.cn/elan/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-windows.zip
```

> ⚠️ **最大的坑**：上交镜像的 Lean 工具链**不在** `/lean/` 路径下，而是在 `/elan/leanprover/lean4/releases/download/` 下。网上很多教程写 `/lean/` 是错的，会 404。
>
> 镜像索引页（可自行核对有哪些版本）：
> `https://mirror.sjtu.edu.cn/elan/leanprover/lean4/releases/download/v4.36.0/?mirror_intel_list`

用浏览器下载，或在 PowerShell 里用：

```powershell
curl.exe -L -o "$env:USERPROFILE\Downloads\lean-4.36.0-windows.zip" `
  "https://mirror.sjtu.edu.cn/elan/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-windows.zip"
```

### 3.3 解压并安装到 elan 目录

zip 内部有一层顶层目录 `lean-4.36.0-windows/`，需要**剥掉这一层**，把 `bin/`、`lib/` 等直接放进：

```
C:\Users\<用户名>\.elan\toolchains\leanprover--lean4---v4.36.0\
```

> ⚠️ **不要用 PowerShell 的 `Expand-Archive`**：解压 849 MB 要 10 分钟以上。用 Python 的 `zipfile` 约 1 分钟搞定。

把下面脚本保存为 `extract_lean.py`（记得把 `<用户名>` 改成你的实际用户名），然后运行 `python extract_lean.py`：

```python
import zipfile, os

zip_path = r"C:\Users\<用户名>\Downloads\lean-4.36.0-windows.zip"
dest     = r"C:\Users\<用户名>\.elan\toolchains\leanprover--lean4---v4.36.0"
top_dir  = "lean-4.36.0-windows/"

os.makedirs(dest, exist_ok=True)
with zipfile.ZipFile(zip_path) as z:
    for info in z.infolist():
        name = info.filename
        if not name.startswith(top_dir):
            continue
        rel = name[len(top_dir):]
        if not rel:
            continue
        target = os.path.join(dest, rel)
        if info.is_dir():
            os.makedirs(target, exist_ok=True)
        else:
            os.makedirs(os.path.dirname(target), exist_ok=True)
            with z.open(info) as src, open(target, "wb") as out:
                out.write(src.read())
print("解压完成:", dest)
```

### 3.4 设为默认工具链并验证

```powershell
elan default leanprover/lean4:v4.36.0
```

在**任意目录**（不局限某个项目）验证：

```powershell
lean --version    # 应输出 Lean (version 4.36.0, ...)
lake --version    # 应输出 Lake version 4.36.0
elan toolchain list
```

看到 `4.36.0` 就说明工具链装好了喵。

---

## 4. 获取 Mathlib 源码（上交镜像）

### 4.1 克隆 mathlib4

上交镜像的 git 仓库地址：

```
https://mirror.sjtu.edu.cn/git/lean4-packages/mathlib4
```

锁定 `v4.36.0` 标签浅克隆（与工具链匹配）：

```bash
cd "C:/Users/<用户名>/lean4"
git clone --depth 1 --branch v4.36.0 https://mirror.sjtu.edu.cn/git/lean4-packages/mathlib4 mathlib4
```

> 如果 `--branch v4.36.0` 报找不到标签，可先不带标签克隆，再切过去：
> ```bash
> git clone --depth 1 https://mirror.sjtu.edu.cn/git/lean4-packages/mathlib4 mathlib4
> cd mathlib4 && git fetch --depth 1 origin tag v4.36.0 && git checkout v4.36.0
> ```

克隆完检查 `mathlib4\lean-toolchain`，内容应为 `leanprover/lean4:v4.36.0`。

### 4.2 关于 Mathlib 的 8 个依赖包

Mathlib 还依赖 8 个配套仓库。它们在镜像上的分布如下：

| 仓库 | 上交镜像 `/git/lean4-packages/` | 备注 |
|------|------|------|
| `batteries` | ✅ 有 | |
| `aesop` | ✅ 有 | |
| `ProofWidgets4` | ✅ 有 | |
| `import-graph` | ✅ 有 | |
| `quote4`（包名 `Qq`） | ✅ 有 | |
| `lean4-cli`（包名 `Cli`） | ✅ 有 | |
| `plausible` | ❌ 无 | 走 GitHub：`https://github.com/leanprover-community/plausible.git` |
| `LeanSearchClient` | ❌ 无 | 走 GitHub：`https://github.com/leanprover-community/LeanSearchClient.git` |

第 5 步的 `lake update` 会自动拉取这些依赖（`git` 协议访问 github.com 一般可用）。若个别包反复失败，可手动克隆到 `.lake/packages/` 对应目录，或参考第 9 节第 6 条。

---

## 5. 创建项目并接入 Mathlib

### 5.1 初始化项目

```bash
cd "C:/Users/<用户名>/lean4"
mkdir myproject && cd myproject
lake init myproject
```

> ⚠️ **新版 `lake init` 生成的是 `lakefile.toml`（不是 `lakefile.lean`）**。转换成我们熟悉的 Lean 格式更方便：
> ```bash
> lake translate-config lean
> ```
> 会生成 `lakefile.lean` 和备份 `lakefile.toml.bak`，可删掉备份和旧的 `lakefile.toml`。

### 5.2 写 lean-toolchain

在项目根目录创建/修改 `lean-toolchain`，内容为一行：

```
leanprover/lean4:v4.36.0
```

（虽然第 3.4 步已设为默认，但项目里显式写死更保险，换机器也不会出错。）

### 5.3 改 lakefile.lean 加依赖

编辑 `lakefile.lean`，加入 `require mathlib from "../mathlib4"`：

```lean
import Lake
open Lake DSL

package "myproject" where
  version := v!"0.1.0"

require mathlib from "../mathlib4"

@[default_target]
lean_lib «Myproject» where
```

> 路径说明：`"../mathlib4"` 是相对于本项目的路径，指向第 4 步的 Mathlib 源码。如果目录结构不同，改成对应的相对路径或绝对路径即可。

### 5.4 解析依赖

```bash
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
```

- 这会生成 `lake-manifest.json`（依赖锁定文件）并下载 8 个依赖包到 `.lake/packages/`
- 前缀 `MATHLIB_NO_CACHE_ON_UPDATE=1` 用来**跳过 update 阶段自动拉缓存的钩子**，避免卡住；缓存放到下一步单独拉

---

## 6. 拉取预编译缓存（关键步骤）

```bash
lake exe cache get
```

这一步会把 **9000+ 个 `.olean` 预编译文件**（实测 9117 个）下载并解压到 `~/.cache/mathlib`，同时填充本项目的 `.lake/build`。

> **为什么必须做**：Mathlib 全量编译需要 1~2 小时；拉缓存只需几分钟，而且缓存是全局共享的——**只拉一次**，以后新建的所有项目直接复用，几秒完成。
> 缓存服务器 `cache.mathlib.org` 国内可达。

看到类似 `... decompressed N files` 的提示即成功。

---

## 7. 配置 VSCode 的 Lean 扩展与 Infoview

这一节最容易出问题，请按顺序逐条确认。

### 7.1 安装 Lean 扩展

在 VSCode 扩展商店搜索 **`leanprover.lean4`** 安装，或命令行：

```powershell
code --install-extension leanprover.lean4
```

（实测版本 `0.0.244`，即当前 marketplace 最新版。）

### 7.2 信任工作区（最常见的"纯文本"元凶！）

打开项目文件夹后，如果 VSCode **左下角显示 "Restricted Mode"（受限模式 / 盾牌图标）**，VSCode 会禁用所有扩展的功能，此时 `.lean` 文件就是"纯文本"，没有高亮、没有 Lean 图标、没有 Infoview。

解决办法二选一：

- 直接点左下角的盾牌 → 选 **"Trust"（信任此文件夹）**
- 或在用户 `settings.json` 里关闭信任限制（见 7.3）

### 7.3 配置用户 settings.json

打开 `C:\Users\<用户名>\AppData\Roaming\Code\User\settings.json`，写入：

```json
{
    "files.associations": {
        "*.lean": "lean4"
    },
    "lean4.infoview.autoOpen": true,
    "lean4.infoview.autoOpenShowsGoal": true,
    "security.workspace.trust.enabled": false,
    "security.workspace.trust.startupPrompt": "never",
    "security.workspace.trust.banner": "never"
}
```

- `files.associations`：强制把 `.lean` 关联到 `lean4` 语言
- `lean4.infoview.autoOpen`：打开 Lean 文件时自动弹出 Infoview
- `security.workspace.trust.*`：关掉受限模式，让扩展正常工作

### 7.4 打开正确的文件夹（极其重要！）

**必须用 `File → Open Folder` 打开项目根目录 `C:\Users\<用户名>\lean4\myproject`**（也就是含 `lakefile.lean` 的那一层）。

两个常见错误：

- ❌ 只双击打开单个 `test.lean` 文件 → 语言服务器不知道项目根目录，找不到 Mathlib
- ❌ 打开的是项目里的**子文件夹**（如只打开 `Myproject\`）→ 没有 `lakefile.lean`，配置不生效，右下角仍是纯文本

打开后，在文件树里双击 `test.lean` / `Myproject.lean`，**右下角状态栏应显示 "Lean 4"**，而不是"纯文本"。

### 7.5 使用 Infoview

- 快捷键 **`Ctrl + Shift + Enter`**：切换 Infoview 面板
- 或 `Ctrl + Shift + P` → 输入 **`Lean 4: Toggle InfoView`**（注意命令名是 **Toggle InfoView**，不是 "Show Info View"）

把光标放在代码上，右侧 Infoview 会显示当前目标状态（goal）。

### 7.6 改完设置必须彻底重启 VSCode

> ⚠️ **关掉窗口 ≠ 退出 VSCode**。很多时候后台还有一堆 `Code.exe` 进程活着，导致新设置迟迟不生效。

彻底退出的方法：

- `Ctrl + Shift + P` → 输入 `Quit` 回车；或
- 任务管理器 → 结束所有 **"Visual Studio Code"** 进程；或 PowerShell：
  ```powershell
  Get-Process Code -ErrorAction SilentlyContinue | Stop-Process -Force
  ```

然后重新打开 VSCode，按 7.4 打开项目根目录。

---

## 8. 最终验证

在项目根目录新建 `test.lean`：

```lean
import Mathlib

#check Nat.add_comm
#check Real.pi_pos

example : (1 : ℝ) + 1 = 2 := by norm_num
```

### 命令行验证

**必须用 `lake env lean`，不能用裸 `lean`**（裸 `lean` 找不到 Mathlib 依赖）：

```bash
lake env lean test.lean
```

预期输出：

```
Nat.add_comm (n m : ℕ) : n + m = m + n
Real.pi_pos : 0 < Real.pi
```

再跑一次完整构建：

```bash
lake build
```

所有 job 通过，即大功告成喵 🎉

### VSCode 验证

打开 `test.lean`，右下角显示 **Lean 4**，`#check` 下方有蓝色信息提示，按 `Ctrl + Shift + Enter` 能看到 Infoview，说明编辑器侧也全部就位。

---

## 9. 常见坑与排查（实测踩过的）

| # | 现象 | 原因 | 解决 |
|---|------|------|------|
| 1 | GitHub 下载被重置、速度几 KB/s | `objects.githubusercontent.com` 直连不稳 | Lean 工具链和 Mathlib 一律走上交镜像（第 3、4 步） |
| 2 | 上交镜像 `/lean/` 返回 404 | 路径记错了 | 正确路径是 `/elan/leanprover/lean4/releases/download/...` |
| 3 | `elan` 自动安装卡住十几分钟 | `api.github.com` 不通 | 手动下载 zip 装到 `~/.elan/toolchains/`（第 3 步） |
| 4 | Windows Git Bash 里路径报错 | Windows 原生 `git.exe`/`curl.exe` 不认 `/c/...`，会解析成 `C:\c\...` | 一律用 `C:/Users/...` 或 `C:\Users\...` 形式 |
| 5 | PowerShell `Expand-Archive` 极慢 | 849 MB 解压要 10+ 分钟 | 用 Python `zipfile`，并剥掉顶层 `lean-4.36.0-windows/` 目录 |
| 6 | Lake 每条命令都卡 5 分钟、反复重置 remote | 配置了全局 `git config url.<镜像>.insteadOf <GitHub>`，Lake 每次检测到 remote URL 与 manifest 不符就重置 | **不要**配置 URL 重写；若已配置，下载完依赖后用 `git config --global --unset-all` 移除，并把 `.lake/packages/*` 各包的 `origin` 改回 manifest 里的 GitHub URL |
| 7 | 找不到 `lakefile.lean`，只有 `lakefile.toml` | 新版 `lake init` 默认生成 TOML | `lake translate-config lean` 转成 Lean 格式 |
| 8 | `lake build` 编译几小时 | 忘了拉预编译缓存 | `lake exe cache get`（第 6 步） |
| 9 | 裸 `lean test.lean` 报 `unknown module prefix 'Mathlib'` | 裸 `lean` 不带 Lake 依赖搜索路径 | 用 `lake env lean test.lean` |
| 10 | VSCode 右下角"纯文本"、无高亮、无 Lean 图标 | ① 受限模式禁用了扩展 ② 打开的不是项目根目录 ③ `.lean` 未关联 ④ 进程没重启 | 依次检查 7.2～7.6：Trust 文件夹、打开根目录、设 `files.associations`、彻底杀 `Code.exe` 重启 |
| 11 | 命令面板搜不到 "Show Info View" | 命令名记错了 | 搜 **`Lean 4: Toggle InfoView`**，或直接按 `Ctrl + Shift + Enter` |
| 12 | VSCode 提示 "Extensions have been modified on disk" | 手动改了扩展目录里的 `package.json` | **不要改扩展程序文件**；让 VSCode 自行 Reload，必要时重装扩展 |

### 排查技巧：确认 VSCode 打开的是哪个文件夹

如果怀疑打开错了目录，可查看：

```
C:\Users\<用户名>\AppData\Roaming\Code\User\workspaceStorage\*\workspace.json
```

其中 `folder` 字段就是该窗口打开的目录；按同目录下 `state.vscdb` 的修改时间排序，最新的即为当前活动窗口。

---

## 10. 附录：命令与地址速查

### 常用命令

```bash
# 版本确认
lean --version
lake --version

# 新建项目（在项目父目录执行）
mkdir myproject && cd myproject
lake init myproject
lake translate-config lean      # 把 lakefile.toml 转成 lakefile.lean

# 依赖与缓存（每个新项目首次）
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get

# 写代码 / 构建
lake env lean test.lean         # 运行单个含 import Mathlib 的文件
lake build                      # 构建整个项目
elan default leanprover/lean4:v4.36.0   # 设默认工具链
```

### 镜像地址一览

| 用途 | 地址 |
|------|------|
| Lean 工具链 zip（v4.36.0） | `https://mirror.sjtu.edu.cn/elan/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-windows.zip` |
| Lean 工具链版本索引 | `https://mirror.sjtu.edu.cn/elan/leanprover/lean4/releases/download/` |
| Mathlib 源码（git） | `https://mirror.sjtu.edu.cn/git/lean4-packages/mathlib4` |
| 其余依赖仓库（git） | `https://mirror.sjtu.edu.cn/git/lean4-packages/<仓库名>` |
| Git for Windows（清华镜像） | `https://mirrors.tuna.tsinghua.edu.cn/github-release/git-for-windows/git/LatestRelease/` |
| VSCode 官网下载 | `https://code.visualstudio.com/` |
| Mathlib 预编译缓存 | `cache.mathlib.org`（由 `lake exe cache get` 自动使用） |

---

> **一句话总结**：Git / VSCode 装好后，Lean 工具链和 Mathlib 全部走上交镜像 → 手动装 v4.36.0 工具链 → 克隆 mathlib4 → 项目里 `require mathlib from "../mathlib4"` → `lake update` + `lake exe cache get` → VSCode 信任文件夹并打开项目根目录 → 直接 `import Mathlib`。喵～
