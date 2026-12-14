module

public import P.M20796

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w855494
open w903466 v767560 w322504 Submodule

section w113612
variable {K : Type} [Field K] {N : w322504.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w152161 (c : ι → Prop) [DecidablePred c] (t : Matrix κ ι K) (x y : ι → N.F) (α : ι → ℝ) :
    w486073 t (fun i => if c i then x i else y i) α =
      w486073 (fun k i => if c i then t k i else 0) x α ⊔ w486073 (fun k i => if c i then 0 else t k i) y α := by
  have zero : ∀ U : N.Sub Unit, v747052.Sub.v345744 (fun _ : κ => (0 : K)) U = ⊥ := fun U => v747052.Sub.w679744 U
  simp only [w486073, ← iSup_sup_eq]
  refine iSup_congr fun i => ?_
  by_cases hc : c i <;> simp [hc, zero]

theorem w969651 (ψ : N.tov747052.Hom N.tov747052)
    (hψ : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), w553964 (M := N) (ψ.app ι S) = w553964 S) {a b : N.F} (o : w560912.w880964 a b)
    (ha : w842033 ψ (hψ Unit) a = a) {x y x' y' : ι → N.F} (hx : ∀ i, w842033 ψ (hψ Unit) (x i) = x' i)
    (hy : ∀ i, w842033 ψ (hψ Unit) (y i) = y' i) (k : ∀ i, w560912.w746031 a b (x i) ∧ w560912.w746031 a b (y i))
    (k' : ∀ i, w560912.w746031 a b (x' i) ∧ w560912.w746031 a b (y' i)) (c : ι → Prop) [DecidablePred c] (t : Matrix κ ι K)
    (α : ι → ℝ) : w553964 (w486073 t (fun i => if c i then x' i else y' i ⊞₂ b) α) =
      w553964 (w486073 t (fun i => if c i then x i else y i ⊞₂ b) α) := by
  have o' : w560912.w880964 a (w842033 ψ (hψ Unit) b) := by simpa only [ha] using (w699730 ψ (hψ Unit)).2 o
  have w043798 : ∀ {z}, w560912.w746031 a b z → w560912.w746031 a (w842033 ψ (hψ Unit) b) (w842033 ψ (hψ Unit) z) := fun hz => by
    simpa only [ha] using w322504.w391645 ψ (hψ Unit) o hz
  rw [← hψ κ (w486073 t (fun i => if c i then x i else y i ⊞₂ b) α), w423369 ψ (hψ Unit)]
  simp only [apply_ite (w842033 ψ (hψ Unit)), w322504.w127528, hx, hy, w152161]
  exact w855575 o o' x' y' (fun i => ⟨(k' i).1, hx i ▸ w043798 (k i).1⟩) (fun i => ⟨(k' i).2, hy i ▸ w043798 (k i).2⟩)
    _ _ α α
end w113612

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

theorem w185742 {R : Type} [CommRing R] {g : w666990 R} {d d' : ℕ} (h : w666990.w231743 g d) (hd : d ≤ d') : w666990.w231743 g d' := by
  refine ⟨fun i hi => h.1 i (hd.trans hi), fun i hi => ?_⟩
  rcases lt_or_ge i d with hlt | w112245
  · exact (h.2 i hlt).trans (Finset.range_mono hd)
  · rw [h.1 i w112245]
    exact Finsupp.support_single_subset.trans (by simpa using hi)
theorem w279703 {g : w666990 (ZMod p)} {d : ℕ} (h : w666990.w231743 g d) : (w691908 p d).map g.1.toLinearMap ≤ w691908 p d := by
  nth_rw 1 [w691908]
  rw [Finsupp.supported_eq_span_single, map_span_le]
  rintro _ ⟨i, hi, rfl⟩
  exact w139535.2 (h.2 i (by simpa using hi))
theorem w091567 {g : w666990 (ZMod p)} {d : ℕ} (h : w666990.w231743 g d) (h' : w666990.w231743 g⁻¹ d) :
    (w691908 p d).map g.1.toLinearMap = w691908 p d :=
  le_antisymm (w279703 h) fun v w573381 => ⟨_, w279703 h' (mem_map_of_mem w573381), g.1.apply_symm_apply v⟩

theorem w593109 (d d' : v954643 p) :
    span (ZMod p) {d + d'} ⊔ span (ZMod p) {d'} = span (ZMod p) {d} ⊔ span (ZMod p) {d'} := by
  have right : ∀ v : v954643 p, d' ∈ span (ZMod p) {v} ⊔ span (ZMod p) {d'} := fun _ =>
    mem_sup_right (mem_span_singleton_self _)
  have left : ∀ v : v954643 p, v ∈ span (ZMod p) {v} ⊔ span (ZMod p) {d'} := fun _ =>
    mem_sup_left (mem_span_singleton_self _)
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;> rw [span_singleton_le_iff_mem]
  · exact add_mem (left d) (right d)
  · simpa using sub_mem (left (d + d')) (right (d + d'))

def Tag.v121055 (d₀ : ℕ) : Tag p → Submodule (ZMod p) (v954643 p)
  | .inl d => span (ZMod p) {d}
  | .inr φ => LinearMap.ker φ.1 ⊓ w691908 p d₀
def Tag.w098372 (d₀ : ℕ) : Tag p → Prop
  | .inl d => d ∈ w691908 p d₀
  | .inr φ => ∀ i, d₀ ≤ i → φ.1 (Finsupp.single i 1) = 0
theorem Tag.w405775 : ∀ τ : Tag p, ∀ᶠ d₀ in atTop, τ.w098372 d₀
  | .inl d => w961784 d
  | .inr φ => eventually_forall_ge_atTop.2 φ.2.2
theorem Tag.w098372.v796781 {d₀ : ℕ} : ∀ {τ : Tag p}, τ.w098372 d₀ → τ.v121055 d₀ ≤ w691908 p d₀
  | .inl _, h => (span_singleton_le_iff_mem _ _).2 h
  | .inr _, _ => inf_le_right
theorem Tag.w027184 {d₀ : ℕ} {g : w921064 p} (hg : (w691908 p d₀).map g.1.toLinearMap = w691908 p d₀) :
    ∀ τ : Tag p, (τ.move g).v121055 d₀ = (τ.v121055 d₀).map g.1.toLinearMap
  | .inl d => by simp [Tag.move, Tag.v121055, map_span]
  | .inr φ => by
    rw [Tag.move, Tag.v121055, Tag.v121055, map_inf _ g.1.injective, hg, LinearMap.ker_comp, map_equiv_eq_comap_symm]

variable {G : w583508 W j} (T : w860538 (w596133 W j) (w071100 G)) [W.IsDense] {D : v873289 W} {η l : ℝ} (h : w478944 p η l)
  (hG : w767388 D η l j G)
include h hG

theorem w571548 {d₀ : ℕ} {g : w234091 p j} (hg : w666990.w231743 g d₀) {g' : v954643 p ≃ₗ[ZMod p] v954643 p}
    (lift : ∀ a, g' (w135277 a) = w135277 (g.1 a)) {w053045 w815867 : Submodule (ZMod p) (v954643 p)} (hB : w053045 ≤ w691908 p d₀)
    (hB' : w815867 ≤ w691908 p d₀) (e : w815867 = w053045.map g'.toLinearMap) :
    T.b.w392085 g (w982633 T w053045) = w982633 T w815867 ∧ T.b.w392085 g (w858857 T d₀ w053045) = w858857 T d₀ w815867 := by
  have move : ∀ d, d₀ ≤ d → (w596133 W j).w392085 g (w332852 G w053045 d) = w332852 G w815867 d := fun d hd => by
    rw [w482659]
    refine w054338 h hG (hB.trans (w237055 hd)) (w185742 hg hd) fun a => ?_
    rw [← lift, e, mem_map_equiv, g'.symm_apply_apply]
  refine ⟨?_, by rw [w858857, T.w250846, move d₀ le_rfl, w858857]⟩
  rw [w982633, T.w125144 g _ (w305012 h hG hB), w982633,
    T.w321749 (w305012 h hG hB') ((eventually_ge_atTop d₀).mono fun d hd => (move d hd).symm)]

theorem w668848 {d₀ : ℕ} : ∀ {τ : Tag p}, τ.w098372 d₀ →
    Sum.elim (fun d => w982633 T (span (ZMod p) {d})) (fun φ => T.w779923.w392085 (w096572 D η l G φ.1)) τ =
      if τ.isLeft then w982633 T (τ.v121055 d₀) else w858857 T d₀ (τ.v121055 d₀) ⊞₂ w202753 T D η l d₀
  | .inl _, _ => rfl
  | .inr φ, hφ => w096195 T h hG φ.2 hφ

theorem w172235 : w736978 (Sum.elim (fun d => w982633 T (span (ZMod p) {d})) fun φ => T.w779923.w392085 (w096572 D η l G φ.1))
    (Tag.move (p := p)) := by
  intro g ι κ _ _ t a α
  let g₀ : w666990 (ZMod p) := ⟨g.1, g.2⟩
  obtain ⟨d₀, ⟨in₁, in₂⟩, below⟩ := (((w666990.w902114 g₀).and (w666990.w902114 g₀⁻¹)).and
    (eventually_all.2 fun i => (Tag.w405775 (a i)).and (Tag.w405775 (Tag.move g (a i))))).exists
  obtain ⟨w199037, -, w640775, lift⟩ := w045009 (p := p) (n := j)
  obtain ⟨g₁, e, hg₁⟩ := lift g₀ d₀ in₁
  have w135209 : ∀ v, g.1 (w135277 v) = w135277 (g₁.1 v) := fun v => by rw [← w640775, e]
  have mapA : (w691908 p d₀).map g.1.toLinearMap = w691908 p d₀ := w091567 in₁ in₂
  have move := fun i => w571548 T h hG hg₁ w135209 (below i).1.v796781 (below i).2.v796781 (Tag.w027184 mapA (a i))
  have left : ∀ τ : Tag p, (τ.move g).isLeft = τ.isLeft := by rintro (_ | _) <;> rfl
  simp only [fun i => w668848 T h hG (below i).1, fun i => w668848 T h hG (below i).2, left]
  exact w969651 (T.b.hom g₁) (T.b.w553964 g₁) (w637344 T h hG d₀)
    (w571548 T h hG hg₁ w135209 le_rfl le_rfl mapA.symm).2 (fun i => (move i).1) (fun i => (move i).2)
    (fun i => ⟨w803567 T h hG (below i).1.v796781, w157811 T h hG (below i).1.v796781⟩)
    (fun i => ⟨w803567 T h hG (below i).2.v796781, w157811 T h hG (below i).2.v796781⟩) _ t α

theorem w905175 {d : v954643 p} {φ : w042895 p} (hφ : w736061 p φ) (hd : φ d ≠ 0) :
    w560912.w880964 (w982633 T (span (ZMod p) {d})) (T.w779923.w392085 (w096572 D η l G φ)) := by
  obtain ⟨d₀, h₁, h₂⟩ := ((w961784 d).and (eventually_forall_ge_atTop.2 hφ.2)).exists
  have hB := (span_singleton_le_iff_mem _ _).2 h₁
  rw [w096195 T h hG hφ h₂]
  refine w769271 T h hG hB inf_le_right ?_ (w603535 hB (mem_span_singleton_self d) hd)
  refine ((disjoint_span_singleton' (by rintro rfl; simp at hd)).2 fun hm => hd ?_).symm.eq_bot
  exact (mem_inf.1 hm).1

theorem w862558 : w559904 (fun d => w982633 T (span (ZMod p) {d})) fun φ => T.w779923.w392085 (w096572 D η l G φ) := by
  have e₀ := w689043 (p := p) 0
  have e₁ := w689043 (p := p) 1
  have s₀ : ∀ i, 2 ≤ i → w864331 p 0 (Finsupp.single i 1) = 0 := fun i hi => Finsupp.single_eq_of_ne (by omega)
  have s₁ : ∀ i, 2 ≤ i → w864331 p 1 (Finsupp.single i 1) = 0 := fun i hi => Finsupp.single_eq_of_ne (by omega)
  have m₀ : e p 0 ∈ w691908 p 2 := w200376 (by omega)
  have m₁ : e p 1 ∈ w691908 p 2 := w200376 (by omega)
  have line : ∀ {v}, v ∈ w691908 p 2 → span (ZMod p) {v} ≤ w691908 p 2 := (span_singleton_le_iff_mem _ _).2
  have w231040 : ∀ {v : v954643 p}, w864331 p 0 v ≠ 0 → span (ZMod p) {v} ⊓ span (ZMod p) {e p 1} = ⊥ := fun {v} w573381 => by
    refine ((disjoint_span_singleton' (by rintro rfl; simp at w573381)).2 fun hm => w573381 ?_).symm.eq_bot
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hm
    simp [w864331, e]
  have w675645 := w231040 (v := e p 0) (by simp [w864331, e])
  have sup : ∀ {φ : w042895 p}, φ (e p 0) ≠ 0 →
      LinearMap.ker φ ⊓ w691908 p 2 ⊔ LinearMap.ker (w864331 p 1) ⊓ w691908 p 2 = w691908 p 2 := fun hφ => by
    rw [sup_comm]
    exact w603535 inf_le_right (v := e p 0) ⟨by simp [w864331, e], m₀⟩ hφ
  have w381247 := sup (φ := w864331 p 0) (by simp [w864331, e])
  have w365569 := w984175 T h hG (line m₀) (line m₁) w675645
  refine ⟨by simpa using w490259 T h hG, w172235 T h hG, fun c d hc => ?_, fun c φ hc hφ => ?_,
    w076317 T h hG (line m₀), w905175 T h hG e₀ (by simp [w864331, e]), w365569, le_antisymm ?_ ?_, ?_, ?_, ?_⟩
  · rw [span_singleton_smul_eq hc.isUnit]
  · obtain ⟨d₀, hd⟩ := (eventually_forall_ge_atTop.2 hφ.2).exists
    rw [w096195 T h hG hφ hd, w096195 T h hG ((w421896 hc).2 hφ) (d₀ := d₀) fun i hi => by
      rw [LinearMap.smul_apply, show φ (Finsupp.single i 1) = 0 from hd i hi, _root_.smul_zero],
      LinearMap.ker_smul _ _ hc]
  · simpa only [w365569, zero_add] using
      (w905175 T h hG e₁ (d := e p 1) (by simp [w864331, e])).w572674 (w982633 T (span (ZMod p) {e p 0}))
  · rw [w096195 T h hG e₁ s₁]
    exact w914994 T h hG ((span_singleton_le_iff_mem _ _).2 ⟨by simp [w864331, e], m₀⟩) inf_le_right
  · rw [w096195 T h hG e₀ s₀, w096195 T h hG e₁ s₁]
    exact w488959 T h hG inf_le_right inf_le_right w381247
  · rw [w887612 T h hG (line (add_mem m₀ m₁)) (line m₁) (w231040 (by simp [w864331, e])),
      w887612 T h hG (line m₀) (line m₁) w675645, w593109]
  · rw [w096195 T h hG e₀ s₀, w096195 T h hG e₁ s₁, w096195 T h hG w296495 (d₀ := 2) fun i hi => by
      rw [LinearMap.add_apply, s₀ i hi, s₁ i hi, add_zero], w362074 T h hG inf_le_right inf_le_right,
      w362074 T h hG inf_le_right inf_le_right, w381247, sup (by simp [w864331, e])]
    congr 5
    ext v
    simp only [mem_inf, LinearMap.mem_ker, LinearMap.add_apply]
    constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, -⟩ <;> simp_all

end w357961.w080701.w855494
