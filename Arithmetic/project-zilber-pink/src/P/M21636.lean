import P.M75417

set_option autoImplicit false
noncomputable section
namespace w228282.v542856
open Matrix Complex w810138
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r n : ℕ}

namespace U
def w585081 (𝔥 : Lie g) (B : Submodule ℚ (w613553 g → ℚ)) (L : Submodule ℚ (Fin n → ℚ)) : Set (w300491 (g + (n + 1))) :=
  {T | ∃ τ ∈ v232593 𝔥, ∃ v ∈ w534672 ℝ (B : Set (w613553 g → ℚ)), ∃ w ∈ w534672 ℂ (L : Set (Fin n → ℚ)), ∃ a,
    T = v749107 τ (w321856 n v) (v201174 a w)}
def w720778 (𝔥 : Lie g) (B : Submodule ℚ (w613553 g → ℚ)) (v₀ : w613553 g → ℚ) (L : Submodule ℚ (Fin n → ℚ)) (w₀ : Fin n → ℚ) :
    Set (w300491 (g + (n + 1))) :=
  {T | ∃ τ ∈ v232593 𝔥, ∃ v ∈ w534672 ℝ (B : Set (w613553 g → ℚ)), ∃ w ∈ w534672 ℂ (L : Set (Fin n → ℚ)), ∃ a,
    T = v749107 τ (w321856 n fun i => (v₀ i : ℝ) + v i) (v201174 a fun j => (w₀ j : ℂ) + w j)}
abbrev w167885 (𝔥 : Lie g) (B : Submodule ℚ (w613553 g → ℚ)) (L : Submodule ℚ (Fin n → ℚ)) : Lie (g + (n + 1)) :=
  mk true 𝔥 (B.map (w432238 ℚ (w613553 g) n)) (w449706 L)
theorem w516146 {𝔪 : Lie (g + r)} {T₀ : w300491 (g + r)} (h : w668408 𝔪 T₀) (T : w300491 (g + r)) : T ∈ v460018 𝔪 T₀ ↔ w668408 𝔪 T :=
  ⟨fun a => ⟨a.1, h.2.1, by simpa using add_mem a.2 h.2.2⟩, fun a => ⟨a.1, sub_mem a.2.2 h.2.2⟩⟩
theorem w266337 (l1 : v804937) {𝔥 : Lie g} {τ : w300491 g} : τ ∈ v232593 𝔥 ↔ τ ∈ w499241 g ∧ w040329 τ ∈ w398963 𝔥 :=
  and_congr_right fun h => ⟨fun ⟨J, a, b⟩ => ((((l1 g).1 τ h).2.2.2.2 J).1 b) ▸ a,
    fun a => ⟨_, a, (((l1 g).1 τ h).2.2.2.2 _).2 rfl⟩⟩
theorem w930331 {𝔥 : Lie g} {B v₀ L w₀} : w996675 (n := n) 𝔥 B v₀ L w₀ ⊆ v003294 g n := by
  rintro p ⟨a, -, w, -, e⟩
  exact ⟨a.1, fun j => by rw [e]; exact exp_ne_zero _⟩

structure w947202 : Prop where
  H : v405338
  l1 : v804937
  w285968 : w129794
  w811016 : w753698
  w599009 : w997614
  w743280 : w008834
  w399601 : w573018
  w605206 : w537219
  w844132 : w858415
  w745251 : w122004
  w747348 : w971503
namespace w947202
variable (Y : w947202)
include Y
theorem w837989 (b : w772616 g r ℚ) {c : w599178 r ℚ} (h : c.IsSymm) : v879467 (v453658 1 b c) :=
  (((Y.H.w066881 g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, h, rfl⟩
theorem w828416 {τ : w300491 g} (hτ : τ ∈ w499241 g) (v : w772616 g r ℝ) {s : w300491 r} (hs : s.IsSymm) (b : w772616 g r ℚ) {c : w599178 r ℚ}
    (h : c.IsSymm) : w913766 (v453658 1 b c) (v749107 τ v s) = v749107 τ (v + w343542 b) (s + v708981 (w343542 c + (2 : ℝ)⁻¹ • w601501 (w343542 b) v)) ∧
      (s + v708981 (w343542 c + (2 : ℝ)⁻¹ • w601501 (w343542 b) v)).IsSymm := by
  have e : toR (1 : v460876 g ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have a := ((Y.H.w894543 g r).2.1 τ hτ v s hs).2.2.2.2 1 (one_mem _) b c h
  have b' := Y.H.w247196 1 b h v
  rw [v156606] at b'
  rw [e, Matrix.one_mul] at a b'
  rw [((Y.H.w079641 g).2.2.1 τ).1] at a
  exact ⟨a, hs.add (w601038 b')⟩
theorem trans {α : v460876 (g + r) ℚ} (p : v879467 α) {𝔲 : Sub r} {𝔩 : Lie (g + r)} {T} (a : w668408 𝔩 T) (u : v482476 g 𝔲 ≤ 𝔩) :
    ∃ w431854, w668408 w431854 (w913766 α T) ∧ v482476 g 𝔲 ≤ w431854 ∧ w913766 α '' v460018 𝔩 T = v460018 w431854 (w913766 α T) ∧ w457948 w431854 (w913766 α T) = w457948 𝔩 T := by
  obtain ⟨w431854, j⟩ := (Y.w599009 _ _ p.1).1 𝔩
  obtain ⟨-, x, y, z⟩ := ((Y.w399601 g r _ p).2.2.2 𝔩 w431854 j).2.2 T a.1
  refine ⟨w431854, x a, fun A hA => ?_, y, z⟩
  have d := SymplecticGroup.symplectic_det p.1
  have e : α * (α⁻¹ * A * α) * α⁻¹ = A := by
    rw [Matrix.mul_assoc α⁻¹, Matrix.mul_nonsing_inv_cancel_left _ _ d, Matrix.mul_nonsing_inv_cancel_right _ _ d]
  have k := (j _).1 (u (((Y.w399601 g r _ p).2.1 𝔲 (α⁻¹ * A * α)).2 (by rw [e]; exact hA)))
  rwa [e] at k
theorem w223838 {τ : w300491 g} (hτ : τ ∈ w499241 g) (v : w613553 g → ℝ) (v₀ : w613553 g → ℚ) (a₀ : ℚ) (w₀ : Fin n → ℚ) : ∃ t : ℂ, ∀ a w,
    w913766 (v453658 1 (w321856 n v₀) (v201174 a₀ w₀)) (v749107 τ (w321856 n v) (v201174 a w)) =
      v749107 τ (w321856 n fun i => (v₀ i : ℝ) + v i) (v201174 (a + t) fun j => (w₀ j : ℂ) + w j) := by
  obtain ⟨t, ht⟩ := w485074 (n := n) (fun i => (v₀ i : ℝ)) v
  have e1 : w343542 (w321856 n v₀) = w321856 n fun i => (v₀ i : ℝ) := w556592 _ Rat.cast_zero v₀
  have e2 : w343542 (v201174 a₀ w₀) = v201174 (a₀ : ℝ) fun j => (w₀ j : ℝ) := w860917 (Rat.castHom ℝ) a₀ w₀
  have w694113 : ∀ (a : ℝ) (w : Fin n → ℝ), v708981 (v201174 a w) = v201174 (a : ℂ) fun j => (w j : ℂ) := w860917 ofRealHom
  refine ⟨(((a₀ : ℝ) + 2⁻¹ * t : ℝ) : ℂ), fun a w => ?_⟩
  rw [(Y.w828416 hτ _ (w581654 a w) _ (w581654 a₀ w₀)).1, e1, e2, ht, w503833, w423351, w694113, w423351, ← w846704]
  congr 2
  · exact add_comm _ _
  · funext j
    simp [add_comm]
theorem move (𝔥 : Lie g) (B) (v₀ : w613553 g → ℚ) (L) (a₀ : ℚ) (w₀ : Fin n → ℚ) :
    w913766 (v453658 1 (w321856 n v₀) (v201174 a₀ w₀)) '' w585081 𝔥 B L = w720778 𝔥 B v₀ L w₀ := by
  ext T
  constructor
  · rintro ⟨_, ⟨τ, hτ, v, w573381, w, hw, a, rfl⟩, rfl⟩
    obtain ⟨t, ht⟩ := Y.w223838 hτ.1 v v₀ a₀ w₀
    exact ⟨τ, hτ, v, w573381, w, hw, _, ht a w⟩
  · rintro ⟨τ, hτ, v, w573381, w, hw, a, rfl⟩
    obtain ⟨t, ht⟩ := Y.w223838 hτ.1 v v₀ a₀ w₀
    exact ⟨_, ⟨τ, hτ, v, w573381, w, hw, a - t, rfl⟩, by rw [ht, sub_add_cancel]⟩
theorem w889559 {𝔥 : Lie g} {B L} (t : w279396 (r := r) 𝔥 B L) {τ : w300491 g} (hτ : τ ∈ w499241 g) (v : w772616 g r ℝ) {s : w300491 r}
    (hs : s.IsSymm) : w668408 (w228282.mk true 𝔥 B L) (v749107 τ v s) ↔ τ ∈ v232593 𝔥 ∧ v ∈ w821985 ℝ B ∧ s ∈ w821985 ℂ L := by
  rw [((Y.w605206 g r _ (Y.H.v509008 hτ v hs)).2.1 𝔥 B L t).1, Y.H.w405555 hτ v hs, Y.H.w760713 hτ v hs, Y.H.w335392 hτ v hs,
    w266337 Y.l1]
  exact and_congr_left' ⟨fun a => ⟨a.1, a.2.2⟩, fun a => ⟨a.1, t.1, a.2⟩⟩
theorem w270426 {𝔥 : Lie g} {B : Submodule ℚ (w613553 g → ℚ)} {L : Submodule ℚ (Fin n → ℚ)}
    (t : w279396 𝔥 (B.map (w432238 ℚ (w613553 g) n)) (w449706 L)) (T) : w668408 (w167885 𝔥 B L) T ↔ T ∈ w585081 𝔥 B L := by
  constructor
  · intro a
    obtain ⟨τ, hτ, v, s, hs, rfl⟩ := Y.H.rep a.1
    obtain ⟨x, y, z⟩ := (Y.w889559 t hτ v hs).1 a
    obtain ⟨v', w573381, rfl⟩ := w536059.1 y
    obtain ⟨w, hw, a', rfl⟩ := w779936.1 z
    exact ⟨τ, x, v', w573381, w, hw, a', rfl⟩
  · rintro ⟨τ, hτ, v, w573381, w, hw, a, rfl⟩
    exact (Y.w889559 t hτ.1 _ (w581654 a w)).2 ⟨hτ, w536059.2 ⟨v, w573381, rfl⟩, w779936.2 ⟨w, hw, a, rfl⟩⟩
theorem w573453 {𝔥 : Lie g} (h : w522554 𝔥) {B : Submodule ℚ (w613553 g → ℚ)} (hB : ∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B) (v₀)
    (L : Submodule ℚ (Fin n → ℚ)) (w₀) {τ} (hτ : τ ∈ v232593 𝔥) : ∃ 𝔪 T, w668408 𝔪 T ∧ v482476 g (w087680 n) ≤ 𝔪 ∧
    v460018 𝔪 T = w720778 𝔥 B v₀ L w₀ ∧ 2 * w457948 𝔪 T = 2 * w810138.w457948 𝔥 τ + Module.finrank ℚ (B.map (w432238 ℚ (w613553 g) n)) +
      2 * Module.finrank ℚ (w449706 L) := by
  have t := w881442 h hB L
  obtain ⟨w456038, w475049, w303567, w824431⟩ := (Y.H.m1 g (n + 1)).2.2.2 true _ _ _ t
  have a := (Y.w270426 t _).2 ⟨τ, hτ, 0, zero_mem _, 0, zero_mem _, 0, rfl⟩
  obtain ⟨𝔪, x, y, z, d⟩ := Y.trans (Y.w837989 (w321856 n v₀) (w581654 0 w₀)) (𝔲 := w087680 n) a fun A hA => by
    obtain ⟨S, hS, rfl⟩ := ((Y.H.m1 g (n + 1)).2.2.1 _ A).1 hA
    exact (w456038 _).2 ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, Submodule.mem_sup_left hS, rfl⟩
  refine ⟨𝔪, _, x, y, ?_, ?_⟩
  · rw [← z, ← Y.move 𝔥 B v₀ L 0 w₀]
    exact congrArg _ (Set.ext fun T => (w516146 a T).trans (Y.w270426 t T))
  · have := (((Y.w605206 g (n + 1) _ a.1).2.2.1 _ a.2.1 (LieSubalgebra.le_normalizer _ ((w456038 _).2
      ⟨1, fun e => absurd e (by decide), 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, rfl⟩))).2.2.2
      (((Y.w743280 g (n + 1)).2.2 _ a.1).2.2.1 _ a).1).2.2
    rw [w475049, w303567, w824431, Y.H.w405555 hτ.1 _ (w581654 0 0)] at this
    rw [d]
    exact this
theorem w784047 (M : ℕ) {τ : w300491 g} (hτ : τ ∈ w499241 g) (x : w613553 g → ℝ) (u : Fin n → ℂ) :
    co M (v458770 (τ, w443008 τ x, fun j => w221971 (u j))) = co M (v749107 τ (w321856 n x) (v201174 (v703851 τ x) u)) := by
  obtain ⟨k, hk⟩ := w396869 u
  rw [w120287, hk, w085907, add_right_comm, w423351 0 _ u, zero_add, add_zero]
  have s1 := w581654 (v703851 τ x) u
  have s2 := s1.add (w581654 0 fun j => (k j : ℂ))
  funext o
  rw [(((Y.w747348 g _).1 _ (Y.H.v509008 hτ _ s1)).2.2.2 M o).1, (((Y.w747348 g _).1 _ (Y.H.v509008 hτ _ s2)).2.2.2 M o).1,
    Y.H.w405555 hτ _ s1, Y.H.w405555 hτ _ s2, Y.H.w760713 hτ _ s1, Y.H.w760713 hτ _ s2, Y.H.w335392 hτ _ s1, Y.H.w335392 hτ _ s2, w158689]
variable {M : ℕ} {𝒯 : Finset (Finset (w529675 g M))}
theorem w294847 (D : v974137 g (n + 1) M (w087680 n)) {τ : w300491 g} (hτ : τ ∈ w499241 g) (x : w613553 g → ℝ) (u : Fin n → ℂ) {T}
    (hT : T ∈ w982834 g (n + 1)) : w478944 (D.θ (v458770 (τ, w443008 τ x, fun j => w221971 (u j)))) (D.θ T) ↔
      ∃ γ ∈ w457624 g (n + 1) M, ∃ a, T = v089970 γ.1 (v749107 τ (w321856 n x) (v201174 a u)) := by
  have s1 := w581654 (v703851 τ x) u
  have m := Y.H.v509008 hτ (w321856 n x) s1
  have k : ∀ t : ℂ, v749107 τ (w321856 n x) (v201174 (v703851 τ x) u) + v394629 g (t • single 0 0 1) = v749107 τ (w321856 n x) (v201174 (v703851 τ x + t) u) :=
    fun t => by rw [← Y.H.w931863 hτ _ s1, w085907, w423351, add_zero]
  rw [v974137.θ, v974137.θ, Y.w784047 M hτ, D.sep _ m T hT, (((Y.w743280 g _).2.2 _ m).2.2.2.2.2 _ D.symm).2.2.2, w088728]
  refine exists_congr fun γ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨_, h, rfl⟩, e⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨_, by rw [e, k]⟩
  · rintro ⟨a, e⟩
    exact ⟨_, ⟨_, Submodule.mem_span_singleton.2 ⟨a - v703851 τ x, rfl⟩, by rw [k, add_sub_cancel]⟩, e⟩
theorem w147086 (w841755 : w521616 g (n + 1) M 𝒯) (D : v974137 g (n + 1) M (w087680 n)) (𝔥 : Lie g) (B v₀ L w₀) :
    up (w982834 g (n + 1)) D.θ v458770 (w996675 𝔥 B v₀ L w₀) = w059429 (w457624 g (n + 1) M) (w720778 𝔥 B v₀ L w₀) := by
  ext T
  constructor
  · rintro ⟨hT, ⟨τ, z, y⟩, ⟨hτ, ⟨v, w573381, e⟩, w, hw, e'⟩, p⟩
    obtain rfl : z = w443008 τ fun i => (v₀ i : ℝ) + v i := e
    obtain rfl : y = fun j => w221971 ((w₀ j : ℂ) + w j) := e'
    obtain ⟨γ, hγ, a, e⟩ := (Y.w294847 D (τ := τ) hτ.1 (fun i => (v₀ i : ℝ) + v i) (fun j => (w₀ j : ℂ) + w j) hT).1 p
    exact ⟨γ, hγ, _, ⟨τ, hτ, v, w573381, w, hw, a, rfl⟩, e⟩
  · rintro ⟨γ, hγ, _, ⟨τ, hτ, v, w573381, w, hw, a, rfl⟩, rfl⟩
    have hT := Y.H.w688049 ((w841755.mem γ).1 hγ).1 (Y.H.v509008 hτ.1 (w321856 n fun i => (v₀ i : ℝ) + v i)
      (w581654 a fun j => (w₀ j : ℂ) + w j))
    exact ⟨hT, (τ, w443008 τ fun i => (v₀ i : ℝ) + v i, fun j => w221971 ((w₀ j : ℂ) + w j)), ⟨hτ, ⟨v, w573381, rfl⟩, w, hw, rfl⟩,
      (Y.w294847 D hτ.1 (fun i => (v₀ i : ℝ) + v i) (fun j => (w₀ j : ℂ) + w j) hT).2 ⟨γ, hγ, a, rfl⟩⟩
theorem v824745 {𝔰 : Lie g} (h : v232593 𝔰 = w499241 g) : v003294 g n = w996675 𝔰 ⊤ 0 ⊤ 0 := by
  refine le_antisymm ?_ w930331
  rintro ⟨τ, z, y⟩ ⟨hτ, hy⟩
  have t : v918804 (v458770 (n := 0) (τ, z, 0)) = τ := by ext i j; simp [v918804, v458770]
  have m : v458770 (n := 0) (τ, z, 0) ∈ w982834 g (0 + 1) :=
    ⟨(Matrix.IsSymm.fromBlocks hτ.1 rfl (isSymm_diagonal _)).submatrix _, by
      have : v918804 (v458770 (n := 0) (τ, z, 0)) ∈ w499241 g := by rw [t]; exact hτ
      exact this⟩
  have e := ((Y.H.w894543 g _).1 _ m).1
  rw [t] at e
  generalize w340883 (v458770 (n := 0) (τ, z, 0)) = v at e
  refine ⟨h.ge hτ, ⟨fun i => v i 0, v237384 _, funext fun i => ?_⟩, fun j => log (y j) / (2 * Real.pi * I), v237384 _,
    funext fun j => ?_⟩
  · have := congrFun (congrFun e (Fin.castAdd _ i)) (Fin.natAdd g 0)
    simp only [v749107, v458770, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      fromBlocks_apply₁₂] at this
    simp only [Pi.zero_apply, Rat.cast_zero, zero_add]
    exact this.symm
  · simp only [Pi.zero_apply, Rat.cast_zero, zero_add, w221971]
    rw [mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log (hy j)]
theorem w992061 (w841755 : w521616 g r M 𝒯) {γ : w467740 (g + r)} (hγ : γ ∈ w457624 g r M) {X : Set (w300491 (g + r))} (hX : X ⊆ w982834 g r) :
    w059429 (w457624 g r M) (v089970 γ.1 '' X) = w059429 (w457624 g r M) X := by
  have p := fun δ (h : δ ∈ w457624 g r M) => ((w841755.mem δ).1 h).1
  ext T
  constructor
  · rintro ⟨δ, hδ, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨δ * γ, mul_mem hδ hγ, x, hx, (Y.H.w939312 (p _ hγ) (p _ hδ) (hX hx)).symm⟩
  · rintro ⟨δ, hδ, x, hx, rfl⟩
    have k := mul_mem hδ (inv_mem hγ)
    refine ⟨_, k, _, ⟨x, hx, rfl⟩, ?_⟩
    rw [← Y.H.w939312 (p _ hγ) (p _ k) (hX hx), inv_mul_cancel_right]
theorem w348525 {γ : w467740 (g + r)} (p : w419489 γ) {𝔲 : Sub r} {𝔩 : Lie (g + r)} {T} (a : w668408 𝔩 T) (u : v482476 g 𝔲 ≤ 𝔩) :
    ∃ w431854 T', w668408 w431854 T' ∧ v482476 g 𝔲 ≤ w431854 ∧ v089970 γ.1 '' v460018 𝔩 T = v460018 w431854 T' := by
  obtain ⟨w431854, x, y, z, -⟩ := Y.trans ((Y.H.w066881 g r).2.2.1 γ p).1 a u
  rw [show v089970 γ.1 = w913766 (v886128 γ.1) from funext (w411693 _)]
  exact ⟨w431854, _, x, y, z⟩
theorem w995028 (w841755 : w521616 g r M 𝒯) {𝔲 : Sub r} {𝔩 𝔪 : Lie (g + r)} {T T₀} (a : w668408 𝔩 T) (u : v482476 g 𝔲 ≤ 𝔩) (a₀ : w668408 𝔪 T₀)
    (u₀ : v482476 g 𝔲 ≤ 𝔪) (h : w059429 (w457624 g r M) (v460018 𝔩 T) ⊆ w059429 (w457624 g r M) (v460018 𝔪 T₀)) :
    ∃ w431854 T', w668408 w431854 T' ∧ v482476 g 𝔲 ≤ w431854 ∧ v460018 w431854 T' ⊆ v460018 𝔪 T₀ ∧ w059429 (w457624 g r M) (v460018 𝔩 T) = w059429 (w457624 g r M) (v460018 w431854 T') := by
  have one : ∀ T : w300491 (g + r), v089970 (1 : w467740 (g + r)).1 T = T := fun T => by
    rw [w411693, show v886128 (1 : w467740 (g + r)).1 = 1 from w047994.w545080]; exact ((Y.H.w079641 _).2.2.1 T).1
  have w831843 : ∀ {𝔨 : Lie (g + r)} {T}, w668408 𝔨 T → w496948 𝔨 T := fun a => (((Y.w743280 g r).2.2 _ a.1).2.2.1 _ a).1
  have : Countable (v460876 (g + r) ℤ) := inferInstanceAs (Countable (w613553 (g + r) → w613553 (g + r) → ℤ))
  obtain ⟨D, Φ, Ξ, c⟩ := Y.w844132 g r 𝔩 T (w831843 a)
  obtain ⟨w802905, w538570, w179563, -, w225275⟩ := c.op
  obtain ⟨_, ⟨γ, hγ, rfl⟩, k⟩ := Y.w745251 g r _ D Φ ((fun γ : w467740 (g + r) => v089970 γ.1 '' v460018 𝔪 T₀) '' (w457624 g r M : Set _)) w802905
    (w538570.isConnected ⟨0, w179563⟩) c.w464246 ((Set.to_countable _).image _) (by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨𝔨, T', x, -, z⟩ := Y.w348525 ((w841755.mem γ).1 hγ).1 a₀ u₀
      exact ⟨𝔨, T', w831843 x, z⟩) (fun T hT => (w225275.le hT).1)
    ⟨0, w179563, Filter.mem_of_superset (w802905.mem_nhds w179563) fun w hw => by
      obtain ⟨γ, hγ, x, hx, e⟩ := h ⟨1, one_mem _, Φ w, w225275.le ⟨w, hw, rfl⟩, (one _).symm⟩
      exact ⟨_, ⟨γ, hγ, rfl⟩, x, hx, e.symm⟩⟩
  have p := ((w841755.mem γ).1 hγ).1
  obtain ⟨w431854, T', x, y, z⟩ := Y.w348525 (w419489.v308409 p) a u
  refine ⟨w431854, T', x, y, ?_, by rw [← z, Y.w992061 w841755 (inv_mem hγ) fun T hT => hT.1]⟩
  rw [← z]
  rintro _ ⟨T₁, h₁, rfl⟩
  obtain ⟨T₂, h₂, rfl⟩ := k (w225275.ge h₁)
  rw [← Y.H.w939312 p (w419489.v308409 p) h₂.1, inv_mul_cancel, one]
  exact h₂
theorem w582376 {𝔩 : Lie (g + (n + 1))} {T} (a : w668408 𝔩 T) (u : v482476 g (w087680 n) ≤ 𝔩) {𝔰 : Lie g} {B₀ x₀ L₀ y₀}
    (h : v460018 𝔩 T ⊆ w720778 𝔰 B₀ x₀ L₀ y₀) : ∃ (𝔥 : Lie g) (B : Submodule ℚ (w613553 g → ℚ)) (v₀ : w613553 g → ℚ)
      (L : Submodule ℚ (Fin n → ℚ)) (w₀ : Fin n → ℚ), (v232593 𝔥).Nonempty ∧ (∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B) ∧
        v460018 𝔩 T = w720778 𝔥 B v₀ L w₀ := by
  obtain ⟨v₀, s₀, w419095, hw⟩ := (Y.w605206 g _ T a.1).1
  obtain ⟨𝔨, x, y, z, -⟩ := Y.trans (Y.w837989 v₀ w419095) a u
  have back : w913766 (v453658 1 (-v₀) (-s₀)) '' v460018 𝔨 (w913766 (v453658 1 v₀ s₀) T) = v460018 𝔩 T := by
    have e : v453658 (1 : v460876 g ℚ) (-v₀) (-s₀) * v453658 1 v₀ s₀ = 1 := by
      rw [(((Y.H.w066881 g _).1 ℚ).2.2 1 (one_mem _) _ _).2.1, ← ((Y.H.w066881 g _).1 ℚ).2.1]
      congr 1 <;> simp [w601501]
    rw [← z, Set.image_image]
    refine (Set.image_congr fun T' hT' => ?_).trans (Set.image_id _)
    rw [← ((Y.H.w258653 g _ T' hT'.1).2.2.2 _ (Y.w837989 v₀ w419095)).2.2 _ (Y.w837989 (-v₀) w419095.neg), e]
    exact ((Y.H.w079641 _).2.2.1 T').1
  have w081994 := w419095.neg
  generalize w913766 (v453658 1 v₀ s₀) T = T' at hw x back
  generalize -v₀ = b at back
  generalize -s₀ = c at back w081994
  have w := ((Y.w743280 g _).2.2 _ x.1).2.1 𝔨 x.2.2 hw
  obtain ⟨t, -, e, -⟩ := (Y.w605206 g _ T' x.1).2.2.1 𝔨 x.2.1 (LieSubalgebra.le_normalizer _ w)
  replace e := e w
  have hE : (single 0 0 1 : w599178 (n + 1) ℚ) ∈ v638756 𝔨 := Submodule.subset_span
    (y (((Y.H.m1 g _).2.2.1 _ _).2 ⟨_, Submodule.subset_span rfl, rfl⟩))
  generalize v918797 𝔨 = 𝔥 at t e
  generalize v527400 𝔨 = B at t e
  generalize v638756 𝔨 = L at t e hE
  subst e
  obtain ⟨τ, hτ, v₁, s₁, hs₁, rfl⟩ := Y.H.rep x.1
  have d := ((Y.w889559 t hτ v₁ hs₁).1 x).1
  have key : ∀ v ∈ B, ∀ s ∈ L, (∀ i (j : Fin n), (v + b) i j.succ = 0) ∧
      (v = 0 → ∀ i j, i ≠ j → (s + c) i j = 0) := fun v w573381 s hs => by
    have s1 : (s.map (Rat.cast : ℚ → ℂ)).IsSymm := (t.2.1 s hs).map _
    obtain ⟨w087246, w105579⟩ := Y.w828416 hτ (w343542 v) s1 b w081994
    obtain ⟨τ', hτ', v', -, w', -, a', w358612⟩ := h (back.le ⟨_, (w516146 x _).2 ((Y.w889559 t hτ (w343542 v) s1).2
      ⟨d, Submodule.subset_span ⟨v, w573381, rfl⟩, Submodule.subset_span ⟨s, hs, rfl⟩⟩), w087246⟩)
    have w862949 := (Y.H.w760713 hτ _ w105579).symm.trans ((congrArg w340883 w358612).trans (Y.H.w760713 hτ'.1 _ (w581654 _ _)))
    have w343697 := (Y.H.w335392 hτ _ w105579).symm.trans ((congrArg w833695 w358612).trans (Y.H.w335392 hτ'.1 _ (w581654 _ _)))
    refine ⟨fun i j => ?_, fun e i j ne => ?_⟩
    · have : ((v i j.succ : ℚ) : ℝ) + (b i j.succ : ℚ) = 0 := congrFun (congrFun w862949 i) j.succ
      rw [Matrix.add_apply]
      exact_mod_cast this
    · rw [e, show w343542 (0 : w772616 g (n + 1) ℚ) = 0 from Matrix.map_zero _ Rat.cast_zero,
        show w601501 (w343542 b) 0 = 0 by simp [w601501], smul_zero, add_zero] at w343697
      have : ((s i j : ℚ) : ℂ) + (((c i j : ℚ) : ℝ) : ℂ) = 0 := (congrFun (congrFun w343697 i) j).trans (w810222 _ _ ne)
      rw [Matrix.add_apply]
      exact_mod_cast this
  obtain ⟨w456038, w475049⟩ := key 0 (zero_mem _) 0 (zero_mem _)
  replace w475049 := w475049 rfl
  rw [zero_add] at w456038 w475049
  have eB : (B.comap (w432238 ℚ (w613553 g) n)).map (w432238 ℚ (w613553 g) n) = B := Submodule.map_comap_eq_self fun v w573381 =>
    ⟨_, (w472061 fun i j => by simpa [w456038] using (key v w573381 0 (zero_mem _)).1 i j).symm⟩
  have eL : w449706 (L.comap (v597811 ℚ n)) = L := by
    refine le_antisymm (sup_le (Submodule.span_le.2 (Set.singleton_subset_iff.2 hE)) (Submodule.map_comap_le _ _))
      fun s hs => ?_
    have e := w152961 (s := s) fun i j ne => by simpa [w475049 i j ne] using (key 0 (zero_mem _) s hs).2 rfl i j ne
    refine w809524.2 ⟨_, ?_, _, e⟩
    have hs' : (v201174 (s 0 0) fun j => s j.succ j.succ / 2) ∈ L := by rw [← e]; exact hs
    have := L.add_mem hs' (L.smul_mem (-s 0 0) hE)
    rw [w085907, w423351, add_neg_cancel, add_zero] at this
    exact this
  refine ⟨𝔥, B.comap (w432238 ℚ (w613553 g) n), fun i => b i 0, L.comap (v597811 ℚ n), fun j => c j.succ j.succ / 2, ⟨τ, d⟩,
    fun a ha v w573381 => ?_, ?_⟩
  · have := t.2.2.1 a ha (w321856 n v) w573381
    rw [w217337] at this
    exact this
  · rw [← back, ← Y.move _ _ _ _ (c 0 0), ← w472061 w456038, ← w152961 w475049]
    refine congrArg _ (Set.ext fun T => (w516146 x T).trans ?_)
    rw [← Y.w270426 (by rw [eB, eL]; exact t), w167885, eB, eL]
end w947202
end U

open U in
theorem w892377 (w085608 : w952054) (m1 : w819929) (w066881 : w867821) (w894543 : w907858) (w258653 : w781981) (w743280 : w008834) (w399601 : w573018) (w605206 : w537219) (w844132 : w858415)
    (w745251 : w122004) (w747348 : w971503) (hb : w701186) : w513363 := by
  intro g n M c 𝒯 G D
  have Y : w947202 := ⟨⟨w085608.w586532, w085608.w524808, m1, w066881, w894543, w258653⟩, w085608.w079153, w085608.w613409, w085608.w978231, w085608.w888149, w743280, w399601, w605206, w844132, w745251, w747348⟩
  have w841755 := hb g (n + 1) M c 𝒯 G
  obtain ⟨τ₀, h₀⟩ := (Y.l1 g).2.2.2
  obtain ⟨-, -, 𝔰, s1, s2, w624511⟩ := (Y.w811016 g τ₀).2.2.2 h₀
  obtain ⟨𝔪, T₀, a₀, u₀, e₀, d₀⟩ := Y.w573453 (n := n) s1.2.1 (B := ⊤) (fun _ _ _ _ => trivial) 0 ⊤ 0 (s2.ge h₀)
  have top : up (w982834 g (n + 1)) D.θ v458770 (v003294 g n) = w059429 (w457624 g (n + 1) M) (v460018 𝔪 T₀) := by
    rw [Y.v824745 s2, Y.w147086 w841755, e₀]
  refine ⟨fun S' => ⟨?_, ?_⟩, 𝔪, T₀, a₀, u₀, top, ?_⟩
  · rintro ⟨h, 𝔩, T, a, u, rfl⟩
    obtain ⟨w431854, T', x, y, z, e⟩ := Y.w995028 w841755 a u a₀ u₀ (h.trans top.le)
    obtain ⟨𝔥, B, v₀, L, w₀, p, q, e'⟩ := Y.w582376 x y (z.trans e₀.le)
    exact ⟨𝔥, B, v₀, L, w₀, p, q, by rw [e, e', Y.w147086 w841755]⟩
  · rintro ⟨𝔥, B, v₀, L, w₀, ⟨τ, hτ⟩, q, rfl⟩
    refine ⟨fun T ⟨a, p, b, e⟩ => ⟨a, p, w930331 b, e⟩, ?_⟩
    obtain ⟨w231979, t1, t2⟩ := (Y.w285968 g).2.1
    have e1 : w398963 (𝔥 ⊓ w231979) = w398963 𝔥 ⊓ w398963 w231979 := by rw [← sInf_pair, (Y.w285968 g).1, iInf_pair]
    have e2 : v232593 (𝔥 ⊓ w231979) = v232593 𝔥 := Set.ext fun τ => by
      rw [w266337 Y.l1, w266337 Y.l1, e1]
      exact and_congr_right fun h => and_iff_left ((t2 _).2 ((Y.l1 g).1 τ h).2.1)
    obtain ⟨w123794, T', a, u, e, -⟩ := Y.w573453 (𝔥 := 𝔥 ⊓ w231979) (fun A hA => (t1 A).1 hA.2) (fun a ha => q a ha.1) v₀ L w₀ (e2.ge hτ)
    exact ⟨w123794, T', a, u, by rw [Y.w147086 w841755, e, w720778, w720778, e2]⟩
  · rw [w624511, w020106, w546131] at d₀
    omega

end w228282.v542856
