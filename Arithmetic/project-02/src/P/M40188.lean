import P.M10377

noncomputable section

namespace w439130.w705092.v651840

open w772194 (w566298 w316825 w095509 w823998)

namespace w312528

open MeasureTheory Set Filter Topology
open scoped ContDiff
open w772194 (v506607 v809484 w117638 w984732 w292380 w553128)

variable {n : ℕ}

theorem w542995 {f g : v506607 n → ℂ} {y : v506607 n} (h : f =ᶠ[𝓝 y] g) (v : v506607 n) :
    w117638 f y v = w117638 g y v := by
  unfold w772194.w117638; rw [h.fderiv_eq]

theorem w865567 {f g : v506607 n → ℂ} {y : v506607 n} (h : f =ᶠ[𝓝 y] g) (v : v506607 n) :
    v809484 f y v = v809484 g y v := by
  unfold w772194.v809484; rw [h.fderiv_eq]

theorem w872859 {f g : v506607 n → ℂ} {y : v506607 n} (h : f =ᶠ[𝓝 y] g) :
    w466165 f y = w466165 g y := by
  funext j; exact w542995 h _

theorem w235699 {a b : v506607 n → v506607 n} {y : v506607 n} (h : a =ᶠ[𝓝 y] b) :
    w783253 a y = w783253 b y := by
  unfold w783253
  exact Finset.sum_congr rfl fun j _ => w865567 (h.mono fun z hz => congrFun hz j) _

theorem w367504 (y : v506607 n) : w466165 (fun _ : v506607 n => (0 : ℂ)) y = 0 := by
  funext j; simp [w466165, w772194.w117638]

theorem w123222 (y : v506607 n) : w783253 (fun _ : v506607 n => (0 : v506607 n)) y = 0 := by
  simp [w783253, w772194.v809484]

theorem w994181 (hK : v825168) {O : Set (v506607 n)} (hO : IsOpen O) {g : v506607 n → ℂ}
    (hg : ContDiffOn ℝ ∞ g O) (v : v506607 n) : ContDiffOn ℝ ∞ (fun z => v809484 g z v) O :=
  fun y hy => ((hK.smooth n g y v (hg.contDiffAt (hO.mem_nhds hy))).1).contDiffWithinAt

theorem w861786 (hK : w183268) {O : Set (v506607 n)} (hO : IsOpen O) {g θ : v506607 n → ℂ}
    (hg : ContDiffOn ℝ ∞ g O) (hθ : w553128 O θ) : IntegrableOn (fun y => g y * θ y) O := by
  have h := (hK.parts n O g θ 0 hO hg hθ).1
  exact (h.1.continuous.integrable_of_hasCompactSupport h.2.1).integrableOn

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {C : w310941 Y n}

theorem w146763 (hG : C.w265654) {O : Set (v506607 n)} {σ : v506607 n → Y} (hS : C.w166675 O σ)
    {ξ : v506607 n} (hξ : ξ ∈ O) :
    σ ξ ∈ C.v202846 ∧ C.p (σ ξ) = ξ ∧ C.sec (σ ξ) =ᶠ[𝓝 ξ] σ := by
  have hp : C.p (σ ξ) = ξ := hS.2.2.2 ξ hξ
  refine ⟨?_, hp, (hG.w793227 O σ hS).2 ξ hξ⟩
  show C.p (σ ξ) ∈ C.base
  rw [hp]; exact hS.2.1 hξ

theorem w381663 (hG : C.w265654) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Y → E} {K : Set (v506607 n)} (hf : C.w109665 K f) {x : Y} (hx : x ∈ C.v202846)
    (hxK : C.p x ∉ K) : f ∘ C.sec x =ᶠ[𝓝 (C.p x)] fun _ => 0 := by
  filter_upwards [hG.w043687 x hx, hf.1.isClosed.isOpen_compl.mem_nhds hxK] with ξ h1 h2
  exact hf.2.2 _ h1.1 (by rw [h1.2.1]; exact h2)

omit [TopologicalSpace Y] in
theorem w046762 (hK : v825168) {v : Y → v506607 n} (w573381 : C.v307400 v) : C.v374654 v := by
  intro x hx
  obtain ⟨g, hg⟩ := w573381 x hx
  have w000881 : (v ∘ C.sec x) =ᶠ[𝓝 (C.p x)] w466165 g := hg.mono fun ξ h => h.2.symm
  have hgx : ContDiffAt ℝ ∞ g (C.p x) := hg.self_of_nhds.1
  refine ContDiffAt.congr_of_eventuallyEq ?_ w000881
  rw [contDiffAt_pi]
  intro j
  exact (hK.smooth n g (C.p x) (w984732 j) hgx).2

theorem w912198 (hK : w032377) (hG : C.w265654) {v : Y → v506607 n} (w573381 : C.v307400 v) :
    C.v556251 v := by
  have hs := w046762 hK.first w573381
  intro O σ hS θ hθ j k
  have hO : IsOpen O := hS.1
  have hc : ContDiffOn ℝ ∞ (v ∘ σ) O := (hG.smooth (v506607 n) v hs).2 O σ hS
  have w960916 : ∀ i, ContDiffOn ℝ ∞ (fun y => (v ∘ σ) y i) O := fun i => contDiffOn_pi.mp hc i
  have ht : ∀ w, w553128 O (fun y => w117638 θ y w) := fun w =>
    (hK.second.parts n O _ θ w hO (w960916 j) hθ).2.2.2.1
  have hint : ∀ i w, IntegrableOn (fun y => (v ∘ σ) y i * w117638 θ y w) O := fun i w =>
    w861786 hK.second hO (w960916 i) (ht w)
  have w047994 : ∫ y in O, (v ∘ σ) y k * w117638 θ y (w984732 j) =
      -∫ y in O, w117638 (fun z => (v ∘ σ) z k) y (w984732 j) * θ y :=
    (hK.second.parts n O _ θ (w984732 j) hO (w960916 k) hθ).2.2.2.2.2
  have w260135 : ∫ y in O, (v ∘ σ) y j * w117638 θ y (w984732 k) =
      -∫ y in O, w117638 (fun z => (v ∘ σ) z j) y (w984732 k) * θ y :=
    (hK.second.parts n O _ θ (w984732 k) hO (w960916 j) hθ).2.2.2.2.2
  have hsym : EqOn (fun y => w117638 (fun z => (v ∘ σ) z k) y (w984732 j) * θ y)
      (fun y => w117638 (fun z => (v ∘ σ) z j) y (w984732 k) * θ y) O := by
    intro ξ hξ
    obtain ⟨hd, hp, w114966⟩ := w146763 hG hS hξ
    obtain ⟨g, hg⟩ := w573381 _ hd
    rw [hp] at hg
    have e : ∀ i, (fun z => (v ∘ σ) z i) =ᶠ[𝓝 ξ] fun z => w117638 g z (w984732 i) := fun i =>
      (hg.and w114966).mono fun z h => by
        show v (σ z) i = w117638 g z (w984732 i)
        rw [← h.2, ← h.1.2]; rfl
    have g2 : ContDiffAt ℝ 2 g ξ := hg.self_of_nhds.1.of_le (by simp)
    simp only
    rw [w542995 (e k), w542995 (e j), hK.second.symm n g ξ (w984732 k) (w984732 j) g2]
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  rw [integral_sub (hint k _) (hint j _), w047994, w260135, setIntegral_congr_fun hO.measurableSet hsym]
  ring

theorem w106653 (hG : C.w265654) {u : Y → ℂ} (hu : C.v374654 u) : C.v307400 (C.w454723 u) := by
  intro x hx
  refine ⟨u ∘ C.sec x, ?_⟩
  filter_upwards [hG.w043687 x hx] with ξ h
  obtain ⟨hd, hp, hs⟩ := h
  have h1 := hu _ hd
  rw [hp] at h1
  have e : u ∘ C.sec (C.sec x ξ) =ᶠ[𝓝 ξ] u ∘ C.sec x := hs.fun_comp u
  refine ⟨h1.congr_of_eventuallyEq e.symm, ?_⟩
  unfold w310941.w454723; rw [hp]; exact (w872859 e).symm

theorem w049350 (hG : C.w265654) {u : Y → ℂ} {K : Set (v506607 n)} (hu : C.w109665 K u) :
    C.w109665 K (C.w454723 u) := by
  refine ⟨hu.1, hu.2.1, fun x hx hxK => ?_⟩
  unfold w310941.w454723
  rw [w872859 (w381663 hG hu hx hxK), w367504]

theorem w689149 (hK : v825168) (hG : C.w265654) {a : Y → v506607 n} (ha : C.v374654 a) :
    C.v374654 (C.w269440 a) := by
  intro x hx
  have e : C.w269440 a ∘ C.sec x =ᶠ[𝓝 (C.p x)] w783253 (a ∘ C.sec x) := by
    filter_upwards [hG.w043687 x hx] with ξ h
    show C.w269440 a (C.sec x ξ) = _
    unfold w310941.w269440; rw [h.2.1]; exact w235699 (h.2.2.fun_comp a)
  refine ContDiffAt.congr_of_eventuallyEq ?_ e
  unfold w783253
  refine ContDiffAt.sum fun j _ => ?_
  exact (hK.smooth n _ _ _ (contDiffAt_pi.mp (ha x hx) j)).1

theorem w365023 (hK : w032377) (hG : C.w265654) {a : Y → v506607 n} (ha : C.v374654 a) :
    C.w609598 a (C.w269440 a) := by
  intro O σ hS θ hθ
  have hO : IsOpen O := hS.1
  have hc : ContDiffOn ℝ ∞ (a ∘ σ) O := (hG.smooth (v506607 n) a ha).2 O σ hS
  have w960916 : ∀ j, ContDiffOn ℝ ∞ (fun y => (a ∘ σ) y j) O := fun j => contDiffOn_pi.mp hc j
  have P : ∀ j, ∫ y in O, (a ∘ σ) y j * v809484 θ y (w984732 j) =
      -∫ y in O, v809484 (fun z => (a ∘ σ) z j) y (w984732 j) * θ y := fun j =>
    (hK.second.parts n O _ θ (w984732 j) hO (w960916 j) hθ).2.2.2.2.1
  have w774279 : ∀ j, IntegrableOn (fun y => (a ∘ σ) y j * v809484 θ y (w984732 j)) O := fun j =>
    w861786 hK.second hO (w960916 j) (hK.second.parts n O _ θ (w984732 j) hO (w960916 j) hθ).2.2.1
  have w932084 : ∀ j, IntegrableOn (fun y => v809484 (fun z => (a ∘ σ) z j) y (w984732 j) * θ y) O :=
    fun j => w861786 hK.second hO (w994181 hK.first hO (w960916 j) _) hθ
  have e : EqOn (fun y => (C.w269440 a ∘ σ) y * θ y)
      (fun y => ∑ j, v809484 (fun z => (a ∘ σ) z j) y (w984732 j) * θ y) O := by
    intro ξ hξ
    obtain ⟨_, hp, w114966⟩ := w146763 hG hS hξ
    show C.w269440 a (σ ξ) * θ ξ = _
    unfold w310941.w269440
    rw [hp, w235699 (w114966.fun_comp a), w783253, Finset.sum_mul]
  rw [setIntegral_congr_fun hO.measurableSet e, integral_finsetSum _ (fun j _ => w932084 j),
    integral_finsetSum _ (fun j _ => w774279 j), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [P j, neg_neg]

theorem w857995 (hG : C.w265654) {a : Y → v506607 n} {K : Set (v506607 n)} (ha : C.w109665 K a) :
    C.w109665 K (C.w269440 a) := by
  refine ⟨ha.1, ha.2.1, fun x hx hxK => ?_⟩
  unfold w310941.w269440
  rw [w235699 (w381663 hG ha hx hxK), w123222]

omit [TopologicalSpace Y] in
theorem w032435 (hK : v825168) {a a' : Y → v506607 n} (c : ℂ) (ha : C.v374654 a)
    (ha' : C.v374654 a') : C.v374654 (a + a') ∧ C.v374654 (c • a) ∧ ∀ x ∈ C.v202846,
      C.w269440 (a + a') x = C.w269440 a x + C.w269440 a' x ∧ C.w269440 (c • a) x = c * C.w269440 a x := by
  have d : ∀ (b : Y → v506607 n), C.v374654 b → ∀ x ∈ C.v202846, ∀ j,
      DifferentiableAt ℝ (fun z => (b ∘ C.sec x) z j) (C.p x) := fun b hb x hx j =>
    (contDiffAt_pi.mp (hb x hx) j).differentiableAt (by simp)
  refine ⟨fun x hx => (ha x hx).add (ha' x hx), fun x hx => (ha x hx).const_smul c,
    fun x hx => ⟨?_, ?_⟩⟩
  · unfold w310941.w269440 w783253
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ =>
      (hK.ring n _ _ (C.p x) (w984732 j) (d a ha x hx j) (d a' ha' x hx j)).1
  · unfold w310941.w269440 w783253
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := (hK.ring n (fun _ => c) _ (C.p x) (w984732 j) (differentiableAt_const c)
      (d a ha x hx j)).2.2.2.2.1
    have h0 : v809484 (fun _ : v506607 n => c) (C.p x) (w984732 j) = 0 := by simp [w772194.v809484]
    rw [h0, zero_mul, add_zero] at h
    exact h

theorem w965215 (hK : w183268) (hG : C.w265654) (hb : IsOpen C.base) {φ : Y → ℝ}
    {κ : v506607 n → ℝ} (hφ : C.v374654 φ) (hκ : ContDiffOn ℝ ∞ κ C.base) :
    C.v374654 (fun x => φ x + κ (C.p x)) ∧ ∀ x ∈ C.v202846, ∀ v,
      C.w499190 (fun x => φ x + κ (C.p x)) x v = C.w499190 φ x v + w292380 κ (C.p x) v := by
  have e : ∀ x ∈ C.v202846, (fun x => φ x + κ (C.p x)) ∘ C.sec x =ᶠ[𝓝 (C.p x)]
      fun z => (φ ∘ C.sec x) z + κ z := by
    intro x hx
    filter_upwards [hG.pull ℝ κ x hx] with z hz
    simp only [Function.comp_apply] at hz ⊢
    rw [hz]
  have hk : ∀ x ∈ C.v202846, ContDiffAt ℝ ∞ κ (C.p x) := fun x hx =>
    hκ.contDiffAt (hb.mem_nhds hx)
  refine ⟨fun x hx => ((hφ x hx).add (hk x hx)).congr_of_eventuallyEq (e x hx),
    fun x hx v => ?_⟩
  unfold w310941.w499190
  rw [(hK.w048799 n _ _ _ v).2 (e x hx)]
  exact (hK.w074797 n _ _ 0 _ v ((hφ x hx).of_le (by simp))
    ((hk x hx).of_le (by simp))).1

theorem w382262 (hK : w032377) (hG : C.w265654) (hb : IsOpen C.base) : C.w738162 where
  exact _ w573381 := ⟨w046762 hK.first w573381, w912198 hK hG w573381⟩
  w454723 _ hu := ⟨w106653 hG hu, fun _ h => w049350 hG h⟩
  w269440 _ ha := ⟨w689149 hK.first hG ha, w365023 hK hG ha, fun _ h => w857995 hG h⟩
  linear _ _ c ha ha' := w032435 hK.first c ha ha'
  w499190 _ _ hφ hκ := w965215 hK.second hG hb hφ hκ

end w312528

theorem w312528 : w777522 := by
  intro hK w932139 n Y _ _ C hC
  exact w312528.w382262 hK (w932139 n Y C hC) hC.isOpen

end w439130.w705092.v651840
