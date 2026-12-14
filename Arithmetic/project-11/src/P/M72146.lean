import P.M88351
import P.M74046
import P.M46515
import P.M40161
import P.M78307

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w816080
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615 w536022)
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867)

private theorem w665369 {L : Type*} [Lattice L] [w919496 L] (a a' b b' : L) :
    w919496.v560712 (a ⊔ a') (b ⊔ b') ≤ w919496.v560712 a b + w919496.v560712 a' b' := by
  have right := w919496.w886451 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [w919496.w654087 (a ⊔ a') (b ⊔ a') (b ⊔ b'), w919496.w886451 a b a']

private theorem w570256 {L : Type*} [Lattice L] [w919496 L] (a a' b b' : L) :
    w919496.v560712 (a ⊓ a') (b ⊓ b') ≤ w919496.v560712 a b + w919496.v560712 a' b' := by
  have right := w919496.w899867 a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [w919496.w654087 (a ⊓ a') (b ⊓ a') (b ⊓ b'), w919496.w899867 a b a']

private theorem w501671 {A : v746865} {d : v622112 A} {n : ℕ} {K : w444176 d n}
    (h : K.w919035) {c c' : ℕ} (hc : c + c' ≤ K.Q ^ 9) :
    2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have hc' : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  have w155540 := h.w473987 (i := 9) (j := 20) (by norm_num)
  have hQ := h.w108856 60
  have hη : K.level.η * K.μ ≤ K.μ / (K.Q : ℝ) ^ 60 := by
    rw [div_eq_mul_one_div, mul_comm K.μ]
    exact mul_le_mul_of_nonneg_right h.trace.2 h.w837146
  have hμ : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ :=
    (le_div_iff₀ hQ).1 (h.w456622.2.2.trans hη)
  have h2 : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    nlinarith [h.w578368, h.w108856 9]
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right h2 hQ.le).trans hμ

namespace v235887
variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : w444176 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : v235887 K dep τ}

theorem w122264.mono (h : K.w919035) (hs : w554842 K dep τ) {T : A.M.Sub Unit}
    {U : w539527 A n (w536022 dep)} {ϱ w457498 : ℝ} {c c' : ℕ} (hT : a.w122264 T U ϱ c)
    (w041845 : ϱ ≤ w457498) (hc : c ≤ c') : a.w122264 T U w457498 c' := by
  obtain ⟨-, -, -, -, -, -, -, hmono, -⟩ := w464206
  obtain ⟨w909964, w277076, w377402⟩ := hT
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  exact ⟨w909964, w277076.trans (mul_le_mul_of_nonneg_right hc' h.w578368.le),
    hmono K.level _ _ _ _ w377402 (mul_le_mul_of_nonneg_right hc' h.w837146)
      fun P _ hP => ⟨hP.1, fun E hE => (hP.2 E hE).trans w041845⟩⟩

private theorem w122264.v346282 (h : K.w919035) {T T' : A.M.Sub Unit}
    {U U' : w539527 A n (w536022 dep)} {ϱ w457498 : ℝ} {c c' : ℕ} (hT : a.w122264 T U ϱ c)
    (hT' : a.w122264 T' U' w457498 c') (hc : c + c' ≤ K.Q ^ 9) :
    a.w122264 (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + w457498 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) ∧
      a.w122264 (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + w457498 + 1 / (K.Q : ℝ) ^ 60)
        (c + c' + 1) := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, -, -, hsum, -⟩ := w464206
  obtain ⟨-, -, hI, -, -, -, -, hR, -⟩ := w683092.w658903
  obtain ⟨w909964, w277076, w377402⟩ := hT
  obtain ⟨w373508, w839933, w096893⟩ := hT'
  obtain ⟨-, hi, w106306, w288196⟩ := hI A d T T' w909964 w373508
  have hD := h.w578368
  have w799057 : ∀ s : Finset Nat.Primes,
      ∑ P ∈ s, A.w640768 P T T' * Real.log (P : ℕ) ≤ ((c : ℝ) + c') * K.D₀ := by
    intro s
    have le : ∑ P ∈ s, Real.log (P : ℕ) * A.w640768 P T T' ≤
        ∑' P : Nat.Primes, Real.log (P : ℕ) * A.w640768 P T T' :=
      (w357961.w927660.w249673 d w909964 w373508).sum_le_tsum s
        fun P _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    unfold w683092.w945147 at hi
    simp only [mul_comm (A.w640768 _ T T')]
    linarith
  have w542968 := hsum K.level (fun P => A.w640768 P T T') _ (1 / (K.Q : ℝ) ^ 60)
    (fun _ => ENNReal.toReal_nonneg) (by have := h.w108856 60; positivity) w799057
  have w001837 := hand K.level _ _ _ _ (hand K.level _ _ _ _ w377402 w096893) w542968
  have w725415 : (c : ℝ) * K.μ + c' * K.μ + 2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast; linarith [w501671 h hc]
  refine ⟨⟨v746865.w842092 w909964 w373508, ?_, hmono K.level _ _ _ _ w001837 w725415
      fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩,
    ⟨v746865.w067405 w909964 w373508, ?_, hmono K.level _ _ _ _ w001837 w725415
      fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩⟩
  · push_cast; linarith
  · linarith [(hR A d P T T' w909964 w373508).1, w665369 (A.red P T) (A.red P T') (U P E) (U' P E),
      w919496.w654087 (A.red P (T ⊔ T')) (A.red P T ⊔ A.red P T') (U P E ⊔ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]
  · push_cast; linarith
  · linarith [(hR A d P T T' w909964 w373508).2, w570256 (A.red P T) (A.red P T') (U P E) (U' P E),
      w919496.w654087 (A.red P (T ⊓ T')) (A.red P T ⊓ A.red P T') (U P E ⊓ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]

theorem w122264.v479243 (h : K.w919035) (hs : w554842 K dep τ) {T T' : A.M.Sub Unit}
    {U U' : w539527 A n (w536022 dep)} {ϱ w457498 : ℝ} {c c' : ℕ} (hT : a.w122264 T U ϱ c)
    (hT' : a.w122264 T' U' w457498 c') (hc : c + c' ≤ K.Q ^ 9) :
    a.w122264 (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + w457498 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) :=
  (hT.v346282 h hT' hc).1

theorem w122264.v467638 (h : K.w919035) (hs : w554842 K dep τ) {T T' : A.M.Sub Unit}
    {U U' : w539527 A n (w536022 dep)} {ϱ w457498 : ℝ} {c c' : ℕ} (hT : a.w122264 T U ϱ c)
    (hT' : a.w122264 T' U' w457498 c') (hc : c + c' ≤ K.Q ^ 9) :
    a.w122264 (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + w457498 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) :=
  (hT.v346282 h hT' hc).2

private theorem w122264.w405228 (h : K.w919035) (hs : w554842 K dep τ) {α : Type}
    (f : α → A.M.Sub Unit) (U : α → w539527 A n (w536022 dep)) (ϱ : ℝ) (c : ℕ) (x : w689164 α)
    (hx : x.v783589 fun i => a.w122264 (f i) (U i) ϱ c) (hw : w756867 x * (c + 1) ≤ K.Q ^ 9) :
    a.w122264 (x.eval f) (fun P E => x.eval fun i => U i P E)
      (w756867 x * ϱ + ((w756867 x : ℝ) - 1) * (1 / (K.Q : ℝ) ^ 60)) (w756867 x * (c + 1) - 1) := by
  induction x with
  | atom i => exact w122264.mono h hs hx (by simp [w756867]) (by simp [w756867])
  | sup x y ihx ihy | inf x y ihx ihy =>
    have hwx := Nat.mul_le_mul_right (c + 1) (w560388.w779380.w548518 x)
    have hwy := Nat.mul_le_mul_right (c + 1) (w560388.w779380.w548518 y)
    change (w756867 x + w756867 y) * (c + 1) ≤ _ at hw
    rw [add_mul] at hw
    have hXY := (ihx hx.1 (by omega)).v346282 h (ihy hx.2 (by omega)) (by omega)
    first
    | refine hXY.1.mono h hs (le_of_eq ?_) (le_of_eq ?_)
    | refine hXY.2.mono h hs (le_of_eq ?_) (le_of_eq ?_)
    · simp only [w756867]; push_cast; ring
    · simp only [w756867]; rw [add_mul]; omega

theorem w122264.eval (h : K.w919035) (hs : w554842 K dep τ) {α : Type}
    (f : α → A.M.Sub Unit) (U : α → w539527 A n (w536022 dep)) (ϱ : ℝ) (c : ℕ) (x : w689164 α)
    (hx : x.v783589 fun i => a.w122264 (f i) (U i) ϱ c) (hw : w756867 x * (c + 1) ≤ K.Q ^ 9) :
    a.w122264 (x.eval f) (fun P E => x.eval fun i => U i P E)
      (w756867 x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (w756867 x * (c + 1)) := by
  refine (w122264.w405228 h hs f U ϱ c x hx hw).mono h hs ?_ (Nat.sub_le _ _)
  have : (1 : ℝ) ≤ w756867 x := by exact_mod_cast w560388.w779380.w548518 x
  have : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 60 := by positivity
  nlinarith

theorem w122264.w624164 (h : K.w919035) (hs : w554842 K dep τ)
    {T T' : A.M.Sub Unit} {U : w539527 A n (w536022 dep)} {ϱ w457498 : ℝ} {c c' : ℕ}
    (hT : a.w122264 T U ϱ c) (hT' : a.w122264 T' U w457498 c') (hc : c + c' ≤ K.Q ^ 9) :
    w919496.v560712 T T' ≤ 2 * (ϱ + w457498 + 1 / (K.Q : ℝ) ^ 60) := by
  obtain ⟨⟨-, -, B₁, hB₁, h₁⟩, ⟨-, -, B₂, hB₂, h₂⟩⟩ := hT.v346282 h hT' hc
  obtain ⟨B₃, w028606, h₃⟩ := (w444176.w977628 (Z' := a.frame) h 1 a.w024166 (fun α => (a.size α).2)
    (w525460 h hs).2.2).2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmono, -⟩ :=
    w776761
  have h2 : ((c + c' + 1 : ℕ) : ℝ) * 2 ≤ (K.Q : ℝ) ^ 60 := by
    have := h.w811410 (i := 9) (j := 60) (by norm_num)
    have := h.w037240 9
    exact_mod_cast (by omega : (c + c' + 1) * 2 ≤ K.Q ^ 60)
  obtain ⟨P, w755951, w982678⟩ : ∃ P ∈ K.level.w473136, P ∉ B₁ ∪ B₂ ∪ B₃ := by
    by_contra! w713276
    have hcard : (K.level.w473136.card : ℝ) ≤ B₁.card + B₂.card + B₃.card := by
      have := (Finset.card_le_card fun P hP => w713276 P hP).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      exact_mod_cast this
    linarith [h.w654594, mul_le_mul_of_nonneg_right h2 h.w837146]
  obtain ⟨E, hE⟩ := h₃ P w755951 fun hB => w982678 (by simp [hB])
  have w745764 := hmono ((P : ℕ) ^ n) a.frame E (10 * K.π) (90 * K.π) hE (by linarith [h.w987722.1])
  have hd₁ := (h₁ P w755951 fun hB => w982678 (by simp [hB])).2 E w745764
  have hd₂ := (h₂ P w755951 fun hB => w982678 (by simp [hB])).2 E w745764
  simp only [sup_idem, inf_idem] at hd₁ hd₂
  have v₁ := w919496.w318761 (A.red P (T ⊔ T')) (U P E)
  have v₂ := w919496.w318761 (A.red P (T ⊓ T')) (U P E)
  rw [show w919496.val (A.red P (T ⊔ T')) = w919496.val (T ⊔ T') from A.w884336 P _, abs_le] at v₁
  rw [show w919496.val (A.red P (T ⊓ T')) = w919496.val (T ⊓ T') from A.w884336 P _, abs_le] at v₂
  change w919496.val (T ⊔ T') - w919496.val (T ⊓ T') ≤ _
  linarith [v₁.1, v₁.2, v₂.1, v₂.2]

private theorem v295377.w529099 (h : K.w919035) (V : a.v295377) {g : w354531} {z : ι → ℤ}
    {s t : w036615 dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : w587580 (w982874 g a.frame) (G.v099498 dep z a.frame) K.π) :
    K.w876224 (G.v099498 dep z a.frame) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.rep s t)
      ((1 : ℕ) * K.w717789 52) 90 1 := by
  have := (((V.rep_spec s t hst).2.1.smul h g a.w024166.1).w606910 (i := 99) h hoff).mono h
    (h.w216088 (by norm_num : 52 ≤ 60)) (by norm_num : 90 ≤ 99) le_rfl
  simpa using this

private theorem v295377.w412391 (h : K.w919035) (hs : w554842 K dep τ)
    (V : a.v295377) {g : w354531} {z : ι → ℤ} {s t : w036615 dep → ℝ≥0} (l : ℤ) (hw : w092124 s t)
    (hy : K.w876224 (G.v099498 dep z a.frame) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.rep s t)
      ((1 : ℕ) * K.w717789 52) 90 1) :
    a.w122264 (w620020.w861925 A g ((V.rep s t).step l)) (a.w696550 z s t l) (1 / (K.Q : ℝ)
        ^ 32) 3 :=
  (a.w813096 h hs 1 1 z s t (g • V.rep s t) l l 0 one_pos hw hy (by simp)).mono h hs
    (by simp) le_rfl

theorem v295377.w449551 (h : K.w919035) (hs : w554842 K dep τ) (V : a.v295377)
    (g : w354531) (z : ι → ℤ) (s t : w036615 dep → ℝ≥0) (l : ℤ) (hw : w092124 s t)
    (hoff : w587580 (w982874 g a.frame) (G.v099498 dep z a.frame) K.π) :
    a.w122264 (w620020.w861925 A g ((V.rep s t).step l)) (a.w696550 z s t l) (1 / (K.Q : ℝ)
        ^ 32) 3 ∧
      (s ≤ t → a.w122264 (w620020.w861925 A g ((V.rep s t).step l)) (a.w696550 0 s t l)
        (1 / (K.Q : ℝ) ^ 32) 3) := by
  have hy := V.w529099 h hw.1 hoff
  refine ⟨V.w412391 h hs l hw hy, fun hle => V.w412391 h hs l hw ?_⟩
  exact (w444176.w067947 _ 0 s t _ _ _ _ _ fun β => Or.inr rfl).2
    ((w444176.w067947 _ z s t _ _ _ _ _ fun β => Or.inl (hle β)).1 hy)

theorem v295377.w379186 (h : K.w919035) (hs : w554842 K dep τ) (V : a.v295377)
    (x : G.v995607 dep (ι → ℤ)) (hx : a.w736792 x) :
    a.w122264 (V.w130487 x) (V.w652067 x) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      a.w122264 (V.w130487 x) (a.w696550 x.y x.s x.t (x.β * K.w338779)) (5 / (K.Q : ℝ) ^ 4)
        3 := by
  have hoff := a.w299417 x.y hx.1
  refine ⟨(V.w449551 h hs _ x.y x.s x.t _ hx.2 hoff).1, ?_⟩
  have w054873 := V.w281947 x.s x.t x.β
  have hl : |((V.level x.s x.t x.β : ℤ) : ℝ) / ((1 : ℕ) : ℝ) - x.β * K.w338779| ≤
      2 * K.w717789 4 := by
    rw [Nat.cast_one, div_one, abs_le]
    constructor <;> linarith [w054873.1, w054873.2]
  have hT := a.w813096 h hs 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2
    (V.w529099 h hx.2.1 hoff) hl
  refine hT.mono h hs ?_ le_rfl
  have e : 2 * (2 * K.w717789 4) / K.w014017 = 4 / (K.Q : ℝ) ^ 4 := by
    rw [w444176.w057680]
    field_simp [h.w355061.ne', (h.w108856 4).ne']
    ring
  have h32 : 1 / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (h.w108856 4) (h.w360916 (by norm_num))
  rw [e]
  linarith [show 1 / (K.Q : ℝ) ^ 4 + 4 / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 by ring]

end v235887

end w403962.w816080
