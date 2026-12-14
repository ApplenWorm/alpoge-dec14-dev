import P.M93737
import P.M16477

noncomputable section

namespace w439130.w902588

open Module
open scoped NNReal Classical

structure w753444 (L : Type) [Field L] where
  ι : Type
  [fint : Fintype ι]
  K : ι → Type
  [field : ∀ i, Field (K i)]
  [alg : ∀ i, Algebra L (K i)]
  [w482450 : ∀ i, w030724 L (K i)]
  X : ∀ i, Frame L (K i)
  w224517 : (Σ i, w877358 L (K i)) → Σ i, w877358 L (K i)
  pos : Nonempty ι
  w460929 : ∀ β, w224517 (w224517 β) = β
  fin : {β | w224517 β ≠ β}.Finite
  other : ∀ β, w224517 β ≠ β → (w224517 β).1 ≠ β.1

attribute [instance] w753444.fint w753444.field w753444.alg w753444.w482450

namespace w753444
variable {L : Type} [Field L] (S : w753444 L)

abbrev n : ℕ := Fintype.card S.ι

def w591428 : Prop := ∀ s : Set S.ι, s.Nonempty → (∀ β : Σ i, w877358 L (S.K i), β.1 ∈ s → (S.w224517 β).1 ∈ s) → s = Set.univ

abbrev w931005 : Type := Σ i, w877358 L (S.K i)

def v259673 : Finset S.w931005 := S.fin.toFinset

def w426872 (i : S.ι) : v211053 L (S.K i) := .v588356 fun P => if ⟨i, P⟩ ∈ S.v259673 then 1 else 0

def d (i : S.ι) : ℤ := ((S.X i).K + S.w426872 i).v957260

def gen (β : S.w931005) : S.K β.1 := (if β ∈ S.v259673 then β.2.v901826 else 1) / (S.X β.1).D β.2.v901826

def w380327 (n : ℤ) (E : ∀ i, v211053 L (S.K i)) : Submodule L (∀ i, S.K i) :=
  .span L {q | (∀ i, q i ∈ (S.X i).R n (n • S.w426872 i + E i)) ∧ ∀ β ∈ S.v259673,
    β.2.val (q β.1 * S.gen β ^ n) = (-1) ^ n * (S.w224517 β).2.val (q (S.w224517 β).1 * S.gen (S.w224517 β) ^ n)}

def w252693 : Prop := (∀ i, 0 ≤ S.d i ∧ (S.d i = 0 → w236986 L (S.K i) = 0)) ∧
  ∀ β ∈ S.v259673, S.d β.1 = 0 ↔ 0 < S.d (S.w224517 β).1

def w076362 : Finset S.w931005 := S.v259673.filter fun β => 0 < S.d β.1

def w278090 (β : S.w931005) : S.w931005 :=
  if h : ∃ β' ∈ S.v259673, β' ≠ β ∧ (S.w224517 β').1 = (S.w224517 β).1 then h.choose else β

end w753444

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

variable (F) in
structure w815563 (S : w753444 L) where
  v : S.ι → Valuation F ℝ≥0
  red : ∀ i, F → S.K i
  z : S.ι → F

variable (Ω F) in
structure w289150 (S : w753444 L) extends w815563 F S where
  sp : w877358 Ω F → S.w931005
  par : S.w931005 → F

namespace w289150
variable {S : w753444 L} (M : w289150 Ω F S) (X : Frame Ω F)

def Over (x : w877358 Ω F) (β : S.w931005) : Prop := M.sp x = β ∨ M.sp x = S.w224517 β

def v129527 (β : S.w931005) : Set F := {a | (∀ x, M.Over x β → x.v494659 0 a) ∧ M.v β.1 a ≤ 1 ∧ M.v (S.w224517 β).1 a ≤ 1}

def v725453 (β : S.w931005) : ℝ := w553964 (M.v (S.w224517 β).1 (M.par β))

def v113546 (β : S.w931005) : ℝ := M.v725453 β + M.v725453 (S.w278090 β)

def v333875 : ℝ := (∑ β ∈ S.v259673, M.v725453 β) / 2

def gen (β : S.w931005) : F := (if β ∈ S.v259673 then M.par β else 1) / X.D (M.par β)

def w393737 (n : ℤ) (i : S.ι) (q : F) : ℝ≥0 := M.v i (q / X.D (M.z i) ^ n)

def w785338 (n : ℤ) (q : F) (i : S.ι) : S.K i := M.red i (q / X.D (M.z i) ^ n)

def push (E : v211053 Ω F) (i : S.ι) : v211053 L (S.K i) :=
  .v588356 fun P => E.sum fun x k => if M.sp x = ⟨i, P⟩ then k else 0

end w289150

structure w398337 (b : Valuation Ω ℝ≥0) {S : w753444 L} (M : w815563 F S) : Prop where
  ext : ∀ i c, M.v i (algebraMap Ω F c) = b c
  inj : Function.Injective M.v
  w315292 : ∀ i f f', M.v i f ≤ 1 → M.v i f' ≤ 1 → M.red i (f + f') = M.red i f + M.red i f'
  w574632 : ∀ i f f', M.v i f ≤ 1 → M.v i f' ≤ 1 → M.red i (f * f') = M.red i f * M.red i f'
  w369072 : ∀ i c, M.red i (algebraMap Ω F (algebraMap L Ω c)) = algebraMap L (S.K i) c
  w156057 : ∀ i f, M.v i f ≤ 1 → (M.red i f = 0 ↔ M.v i f < 1)
  w429765 : ∀ i y, ∃ f, M.v i f ≤ 1 ∧ M.red i f = y
  frame : ∀ i, M.v i (M.z i) ≤ 1 ∧ M.red i (M.z i) = (S.X i).x

structure w887255 (X : Frame Ω F) (b : Valuation Ω ℝ≥0) {S : w753444 L} (M : w289150 Ω F S) : Prop
    extends w398337 b M.tow815563 where
  group : ∀ i f, ∃ c, M.v i f = b c
  w107538 : ∀ i (a : Derivation ℤ F F), (∀ c, M.v i (a (algebraMap Ω F c)) ≤ b c) → M.v i (a (M.z i)) ≤ 1 →
    ∀ f, M.v i (a f) ≤ M.v i f
  w571671 : ∀ β, ∃ x, M.Over x β
  value : ∀ β, ∀ a ∈ M.v129527 β, β.2.v494659 0 (M.red β.1 a) ∧
    ∀ x, M.Over x β → b (x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) < 1
  lift : ∀ (β : S.w931005) y, β.2.v494659 0 y → ∃ a ∈ M.v129527 β, M.red β.1 a = y ∧
    (β ∈ S.v259673 → M.red (S.w224517 β).1 a = algebraMap L _ (β.2.val y))
  slope : ∀ β a (c c' : Ω), M.v β.1 (c • a) = 1 → M.v (S.w224517 β).1 (c' • a) = 1 →
    ∑ᶠ (x) (_ : M.Over x β), x.v121985 a = β.2.v121985 (M.red β.1 (c • a)) +
      if β ∈ S.v259673 then (S.w224517 β).2.v121985 (M.red (S.w224517 β).1 (c' • a)) else 0
  par : ∀ β, M.par β ∈ M.v129527 β ∧ β.2.v121985 (M.red β.1 (M.par β)) = 1 ∧
    (β ∈ S.v259673 → ∃ c, c ≠ 0 ∧ b c < 1 ∧ M.par β * M.par (S.w224517 β) = algebraMap Ω F c)
  centre : ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → ∃ β, ∀ a ∈ M.v129527 β, w a ≤ 1
  count : 2 * (w236986 Ω F + S.n) = 2 * ∑ i, w236986 L (S.K i) + S.v259673.card + 2
  dim : ∀ (s : S.ι → F) (W : Submodule Ω F), s ≠ 0 → Module.Finite Ω W →
    v885827 b (fun q => Finset.univ.sup fun i => M.v i (q * s i)) W

def w549286 (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (z : F) : Prop :=
  ∀ c, w (algebraMap Ω F c) = b c ∧ w (z - algebraMap Ω F c) = max 1 (b c)

def w460837 (X : Frame Ω F) (n : ℤ) (b : Valuation Ω ℝ≥0) (q : F) : ℝ≥0 :=
  sSup {s | ∃ w z, w549286 b w z ∧ s = w (q / X.D z ^ n)}

variable (L) in
def delta (X : Frame Ω F) (b : Valuation Ω ℝ≥0) : ℝ :=
  sInf {s | ∃ (S : w753444 L) (M : w289150 Ω F S), w887255 X b M ∧ S.w252693 ∧ s = M.v333875}

structure w915408 (X : Frame Ω F) (b : Valuation Ω ℝ≥0) {S : w753444 L} (M : w289150 Ω F S) (β : S.w931005) (η : ℝ)
    (m : Valuation F ℝ≥0) (x y : F) (c : Ω) (A : Subring F) : Prop where
  size : c ≠ 0 ∧ b c < 1 ∧ M.v113546 β - η ≤ 2 * w553964 (b c) ∧ 2 * w553964 (b c) ≤ M.v113546 β
  mul : x * y = algebraMap Ω F (c ^ 2)
  w290733 : w549286 b m (x / algebraMap Ω F c)
  le : ∀ a ∈ A, m a ≤ 1
  split : ∀ a ∈ A, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ A, ∃ a'' ∈ A, a = algebraMap Ω F e + x * a' + y * a''
  w107538 : ∀ f, m (x * X.D f / X.D x) ≤ m f
  w502884 : ∀ W : Submodule Ω F, Module.Finite Ω W → v885827 b m W
  form : ∀ n ≥ (2 : ℤ), ∀ q ∈ X.R n 0, w460837 X n b q ≤ 1 → q * (x / X.D x) ^ n ∈ A ∧
    (M.w785338 X n q β.1 ≠ 0 →
      w553964 (m (q * (x / X.D x) ^ n)) ≤ β.2.v121985 (M.w785338 X n q β.1 * S.gen β ^ n) * ((M.v113546 β + η) / 2))

variable (L F) in
structure v861911 (t : Ω) where
  N : v752461 L t
  X : Frame Ω F
  ρ : (Ω ≃ₐ[N.1] Ω) →* (F ≃+* F)
  w144029 : ∀ γ c, ρ γ (algebraMap Ω F c) = algebraMap Ω F (γ c)
  fix : ∀ γ, ρ γ X.x = X.x
  cont : ∀ f, ∃ N' : v752461 L t, ∀ γ, (∀ a ∈ N'.1, γ a = a) → ρ γ f = f

namespace v861911
variable {t : Ω} (C : v861911 L F t)

def ν (n : ℤ) (b : w267866 L t) : F → ℝ≥0 := w460837 C.X n b.1

def w746031 (b : w267866 L t) {S : w753444 L} (M : w289150 Ω F S) : Prop :=
  ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.w492574 γ b → ∀ i, ∃ j, ∀ f, M.v j (C.ρ γ f) = M.v i f

def w767388 (b : w267866 L t) : Prop := ∃ (S : w753444 L) (M : w289150 Ω F S), w887255 C.X b.1 M ∧ S.v259673 = ∅ ∧
  ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.w492574 γ b → ∀ i f, M.v i f ≤ 1 → M.v i (C.ρ γ f - f) < 1

def hat (n : ℤ) (b : w267866 L t) : F → ℝ≥0 := v386819 b.1 {q | q ∈ C.X.R n 0 ∧ (∀ γ, C.ρ γ q = q) ∧ C.ν n b q ≤ 1}

def v426578 : ℝ := v463997 fun b : w267866 L t => delta L C.X b.1

def la : ℝ := (w180682 (C.ν 2) (C.X.R 2 0) + C.v426578) / 13

def w488808 : ℝ := 12 * C.la - C.v426578

end v861911

def w076561 (X : Frame Ω F) (a : Derivation ℤ F F) (q : F) : Ω := ∑ᶠ P : w877358 Ω F, X.v163401 P (q * a P.v901826 / X.D P.v901826)

def w076961 (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F) : Prop := ∀ c, a (algebraMap Ω F c) = algebraMap Ω F (d c)

def w546972 (X : Frame Ω F) : Prop :=
  ∀ q ∈ X.R 2 0, (∀ (d : Derivation ℤ Ω Ω) a, w076961 d a → w076561 X a q = 0) → q = 0

end w439130.w902588
