import P.M06254

set_option autoImplicit false

noncomputable section
namespace w228282.B
open Matrix Complex w810138

variable {g r M : ℕ}

structure v479324 : Prop where
  w079641 : v972529
  a2 : v011509
  w550863 : w526792
  m1 : w819929
  w066881 : w867821
  w894543 : w907858
  w258653 : w781981
  hf : w811979
  w747348 : w971503
  law : w874812

theorem w906773 {κ : Type} (x : κ → ℂ) : w478944 x x := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
theorem w203803 {κ : Type} {x y : κ → ℂ} (h : w478944 x y) : w478944 y x :=
  let ⟨s, hs, e⟩ := h; ⟨s⁻¹, inv_ne_zero hs, by rw [e, inv_smul_smul₀ hs]⟩
theorem w864450 {κ : Type} {x y z : κ → ℂ} (h : w478944 x y) (h' : w478944 y z) : w478944 x z :=
  let ⟨s, hs, e⟩ := h; let ⟨t, ht, e'⟩ := h'; ⟨t * s, mul_ne_zero ht hs, by rw [e', e, smul_smul]⟩
theorem w118667 (a : ℂ) (n : ℕ) : ex a ^ n = ex (n * a) := by rw [ex, ex, ← exp_nat_mul]; congr 1; ring

def w097175 (o : w570889 r) : Fin r → ℝ := w283547 (w569478 o)
def w914363 (S : w300491 r) (o : w570889 r) : ℂ := v054026 (w097175 o) ⬝ᵥ S *ᵥ v054026 (w097175 o)
def v201174 (j : Fin r) : w570889 r := some ⟨(j, j), le_rfl⟩

theorem w742262 {T : w300491 (g + r)} (hT : T ∈ w982834 g r) (o : w570889 r) (c : w529675 g M) :
    co M T (o, c) = v892529 M (v918804 T) (w340883 T *ᵥ w097175 o) c * ex (w914363 (w833695 T) o / 2) := by
  rw [w210605 hT, w857384]; rfl

theorem w708098 (j : Fin r) : w097175 (v201174 j) = Pi.single j 1 := by
  funext k; simp [w097175, w283547, w569478, v201174, Pi.single_apply]

theorem w723787 (j : Fin r) : v054026 (w097175 (v201174 j)) = Pi.single j 1 := by
  funext k; simp [v054026, w708098, Pi.single_apply, apply_ite]

theorem w659464 (S S' : w300491 r) (o : w570889 r) : w914363 (S + S') o = w914363 S o + w914363 S' o := by
  rw [w914363, add_mulVec, dotProduct_add]; rfl

theorem w468908 (A : w599178 r ℝ) (o : w570889 r) : w914363 (v708981 A) o = ((w097175 o ⬝ᵥ A *ᵥ w097175 o : ℝ) : ℂ) := by
  rw [w389724, w948258]; rfl

theorem v969489 {D : w300491 r} (hD : D.IsSymm) (i j : Fin r) :
    D i j = w914363 D (v201174 i) ∨ ∃ o, 2 * D i j = w914363 D o - w914363 D (v201174 i) - w914363 D (v201174 j) := by
  have h0 : ∀ i, w914363 D (v201174 i) = D i i := fun i => by simp [w914363, w723787]
  have h1 : ∀ i j (h : i < j), w914363 D (some ⟨(i, j), h.le⟩) = D i i + D i j + (D j i + D j j) := fun i j h => by
    have : v054026 (w097175 (some ⟨(i, j), h.le⟩)) = Pi.single i 1 + Pi.single j 1 := by
      funext k
      by_cases a : k = i
      · simp [v054026, w097175, w283547, w569478, a, h.ne]
      · by_cases b : k = j
        · simp [v054026, w097175, w283547, w569478, b, h.ne']
        · simp [v054026, w097175, w283547, w569478, a, b]
    simp [w914363, this, mulVec_add, add_dotProduct]
    ring
  rcases lt_trichotomy i j with h | rfl | h
  · exact .inr ⟨_, by rw [h1 i j h, h0, h0, hD.apply i j]; ring⟩
  · exact .inl (h0 i).symm
  · exact .inr ⟨_, by rw [h1 j i h, h0, h0, hD.apply i j]; ring⟩

theorem w840028 (γ : v460876 g ℚ) (b : w772616 g r ℚ) (c : w599178 r ℚ) (i : w613553 g) (j : Fin r) :
    v453658 γ b c (w694113 g r (.inl i)) (w694113 g r (.inr (.inr j))) = b i j := by simp [v453658, w683382]

theorem w786860 (γ : v460876 g ℚ) (b : w772616 g r ℚ) (c : w599178 r ℚ) (i j : Fin r) :
    v453658 γ b c (w694113 g r (.inr (.inl i))) (w694113 g r (.inr (.inr j))) = c i j - 2⁻¹ * (bᵀ * J (Fin g) ℚ * b) i j := by
  simp [v453658, w683382]

namespace v479324
variable (X : v479324) {γ δ : w467740 (g + r)} {γ₀ : w467740 g} {b : w772616 g r ℤ} {c : w599178 r ℚ} {T : w300491 (g + r)}
include X

theorem w893815 : w419489 (1 : w467740 (g + r)) := let ⟨P, h⟩ := (X.w066881 g r).2.1; (h _).1 P.one_mem
theorem w698765 (h1 : w419489 γ) (h2 : w419489 δ) : w419489 (γ * δ) :=
  let ⟨P, h⟩ := (X.w066881 g r).2.1; (h _).1 (P.mul_mem ((h _).2 h1) ((h _).2 h2))
theorem w208700 (h1 : w419489 γ) : w419489 γ⁻¹ := let ⟨P, h⟩ := (X.w066881 g r).2.1; (h _).1 (P.inv_mem ((h _).2 h1))

theorem w893910 (h : w419489 γ) (hT : T ∈ w982834 g r) : v089970 γ.1 T ∈ w982834 g r := by
  rw [(X.w079641 _).1]; exact ((X.w258653 g r T hT).2.2.2 _ ((X.w066881 g r).2.2.1 γ h).1).1

theorem w963817 (h : w419489 γ) (h' : w419489 δ) (hT : T ∈ w982834 g r) : v089970 (γ * δ).1 T = v089970 γ.1 (v089970 δ.1 T) := by
  have e : v886128 (γ * δ).1 = v886128 γ.1 * v886128 δ.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [(X.w079641 _).1, (X.w079641 _).1, (X.w079641 _).1, e]
  exact ((X.w258653 g r T hT).2.2.2 _ ((X.w066881 g r).2.2.1 δ h').1).2.2 _ ((X.w066881 g r).2.2.1 γ h).1

theorem v834731 (T : w300491 (g + r)) : v089970 (1 : w467740 (g + r)).1 T = T := by
  have e : v886128 (1 : w467740 (g + r)).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [(X.w079641 _).1, e]; exact ((X.w079641 _).2.2.1 T).1

theorem w640582 (γ₀ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) : v089970 γ₀.1 τ ∈ w499241 g := by
  rw [(X.w079641 _).1]; exact (((X.w079641 g).2.2.2 _ ((X.w079641 g).2.1 γ₀).1).2 τ hτ).1

theorem v903243 (h : w419489 γ) (e : v886128 γ.1 = v453658 (v886128 γ₀.1) (b.map Int.cast) c) : c.IsSymm := by
  obtain ⟨γ', -, b', c', hc, e'⟩ := (((X.w066881 g r).1 ℚ).1 _).1 ((X.w066881 g r).2.2.1 γ h).1
  rw [e] at e'
  obtain rfl : b.map Int.cast = b' := Matrix.ext fun i j =>
    (w840028 (v886128 γ₀.1) _ c i j).symm.trans (by rw [e', w840028])
  obtain rfl : c = c' := Matrix.ext fun i j => sub_left_injective
    ((w786860 (v886128 γ₀.1) (b.map Int.cast) c i j).symm.trans (by rw [e', w786860]))
  exact hc

theorem w411693 (h : w419489 γ) (e : v886128 γ.1 = v453658 (v886128 γ₀.1) (b.map Int.cast) c) (hT : T ∈ w982834 g r) :
    v089970 γ.1 T = v749107 (v089970 γ₀.1 (v918804 T)) (toR (v886128 γ₀.1) * w340883 T + w343542 (b.map Int.cast))
      (w833695 T + v708981 (w343542 c + (2 : ℝ)⁻¹ • w601501 (w343542 (b.map Int.cast)) (toR (v886128 γ₀.1) * w340883 T))) := by
  obtain ⟨a1, a2, -⟩ := (X.w894543 g r).1 T hT
  have := ((X.w894543 g r).2.1 (v918804 T) hT.2 (w340883 T) _ a2).2.2.2.2 _ ((X.w079641 g).2.1 γ₀).1 (b.map Int.cast) c (X.v903243 h e)
  rwa [a1, ← e, ← (X.w079641 _).1, ← (X.w079641 _).1] at this

theorem w726765 (h : w419489 γ) (e : v886128 γ.1 = v453658 (v886128 γ₀.1) (b.map Int.cast) c) (hT : T ∈ w982834 g r) :
    v918804 (v089970 γ.1 T) = v089970 γ₀.1 (v918804 T) ∧ w340883 (v089970 γ.1 T) = toR (v886128 γ₀.1) * w340883 T + w343542 (b.map Int.cast) ∧
      w833695 (v089970 γ.1 T) = w833695 T + v708981 (w343542 c + (2 : ℝ)⁻¹ • w601501 (w343542 (b.map Int.cast)) (toR (v886128 γ₀.1) * w340883 T)) := by
  obtain ⟨-, w583709, w462446, w810668, -⟩ := (X.w894543 g r).2.1 _ (X.w640582 γ₀ (τ := v918804 T) hT.2)
    (toR (v886128 γ₀.1) * w340883 T + w343542 (b.map Int.cast))
    (w833695 T + v708981 (w343542 c + (2 : ℝ)⁻¹ • w601501 (w343542 (b.map Int.cast)) (toR (v886128 γ₀.1) * w340883 T)))
    (((X.w894543 g r).1 T hT).2.1.add (IsSymm.map (((X.v903243 h e).map _).add
      (((X.m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _)) ofReal))
  rw [X.w411693 h e hT]
  exact ⟨w583709, w462446, w810668⟩

theorem w795698 (h : w419489 γ) (e : v886128 γ.1 = v453658 (v886128 γ₀.1) (b.map Int.cast) c) (hT : T ∈ w982834 g r) (o : w570889 r)
    (k : w529675 g M) : co M (v089970 γ.1 T) (o, k) =
      ex (w524161 (b *ᵥ w569478 o) / 2 + (w438876 (b *ᵥ w569478 o) (w899098 k) : ℂ) / M + w914363 (v708981 (w343542 c)) o / 2) *
        v892529 M (v089970 γ₀.1 (v918804 T)) (toR (v886128 γ₀.1) *ᵥ w340883 T *ᵥ w097175 o) k * ex (w914363 (w833695 T) o / 2) := by
  obtain ⟨p1, p2, w042049⟩ := X.w726765 h e hT
  have e1 : w343542 (b.map Int.cast) *ᵥ w097175 o = w283547 (b *ᵥ w569478 o) := (w471976 _ _).symm
  rw [w742262 (X.w893910 h hT), p1, p2, w042049, add_mulVec, e1, ← mulVec_mulVec, v544306, w659464, w468908, w468908, add_mulVec,
    smul_mulVec, dotProduct_add, dotProduct_smul, w288363, e1, ← mulVec_mulVec, ← v407895, mul_right_comm, ← w958366,
    mul_right_comm, ← w958366, smul_eq_mul]
  congr 2
  push_cast; ring

theorem w536674 (hM : 0 < M) (h2 : 2 ∣ M) (h : w419489 γ) : ∃ (π : w529675 g M ≃ w529675 g M) (n : w247873 g r M → ℤ),
    ∀ T ∈ w982834 g r, ∃ s : ℂ, s ≠ 0 ∧ ∀ k, co M (v089970 γ.1 T) (k.1, π k.2) = s * ex (n k / (4 * M)) * co M T k := by
  obtain ⟨-, γ₀, b, c, -, e⟩ := (X.w066881 g r).2.2.1 γ h
  obtain ⟨π, n, H⟩ := w821571 X.law hM h2 γ₀
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  refine ⟨π, fun k => n k.2 + 2 * M * w524161 (b *ᵥ w569478 k.1) + 4 * w438876 (b *ᵥ w569478 k.1) (w899098 (π k.2)) +
    M * (w569478 k.1 ⬝ᵥ c *ᵥ w569478 k.1), fun T hT => ?_⟩
  obtain ⟨s, hs, H⟩ := H (v918804 T) hT.2
  refine ⟨s, hs, fun ⟨o, k⟩ => ?_⟩
  have e1 : w914363 (v708981 (w343542 ((2 : ℚ)⁻¹ • c.map Int.cast))) o = 2⁻¹ * ((w569478 o ⬝ᵥ c *ᵥ w569478 o : ℤ) : ℂ) := by
    simp only [w914363, v054026, w097175, w283547, v708981, w343542, dotProduct, mulVec, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have w456038 : ∀ a b c f h : ℂ, a + b = c → ex a * (s * ex b * f) * h = s * ex c * (f * h) := fun a b c f h e => by
    rw [← e, w958366]; ring
  rw [X.w795698 h e hT, H, w742262 hT, e1]
  refine w456038 _ _ _ _ _ ?_
  push_cast; field_simp; ring

theorem w626171 (hM : 0 < M) (h2 : 2 ∣ M) (h : w419489 γ) {T' : w300491 (g + r)} (hT : T ∈ w982834 g r) (hT' : T' ∈ w982834 g r)
    (hp : w478944 (co M T) (co M T')) : w478944 (co M (v089970 γ.1 T)) (co M (v089970 γ.1 T')) := by
  obtain ⟨π, n, H⟩ := X.w536674 hM h2 h
  obtain ⟨s, hs, e⟩ := H T hT
  obtain ⟨s', hs', e'⟩ := H T' hT'
  obtain ⟨κ, hκ, w568829⟩ := hp
  refine ⟨s' * κ / s, div_ne_zero (mul_ne_zero hs' hκ) hs, funext fun ⟨o, k⟩ => ?_⟩
  obtain ⟨k, rfl⟩ := π.surjective k
  rw [Pi.smul_apply, e (o, k), e' (o, k), w568829, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  field_simp

theorem w400932 (γ : w467740 (g + r)) :
    γ ∈ w457624 g r M ↔ w419489 γ ∧ ∀ T ∈ w982834 g r, w478944 (co M T) (co M (v089970 γ.1 T)) := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem γ h => exact h
  | one => exact ⟨X.w893815, fun T _ => by rw [X.v834731]; exact w906773 _⟩
  | mul γ δ _ _ h h' => exact ⟨X.w698765 h.1 h'.1, fun T hT => by
      rw [X.w963817 h.1 h'.1 hT]; exact w864450 (h'.2 T hT) (h.2 _ (X.w893910 h'.1 hT))⟩
  | inv γ _ h =>
    refine ⟨X.w208700 h.1, fun T hT => w203803 ?_⟩
    have := h.2 _ (X.w893910 (X.w208700 h.1) hT)
    rwa [← X.w963817 h.1 (X.w208700 h.1) hT, mul_inv_cancel, X.v834731] at this

theorem w276259 (hM : 0 < M) (h2 : 2 ∣ M) : ∃ G : Finset (w467740 (g + r)), ∀ γ, w419489 γ →
    (∀ δ ∈ w457624 g r M, γ * δ * γ⁻¹ ∈ w457624 g r M) ∧ ∃ γ' ∈ G, w419489 γ' ∧ γ'⁻¹ * γ ∈ w457624 g r M := by
  classical
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  haveI : NeZero (4 * M) := ⟨by omega⟩
  haveI : Nonempty {γ : w467740 (g + r) // w419489 γ} := ⟨⟨1, X.w893815⟩⟩
  choose π n H using fun γ : {γ : w467740 (g + r) // w419489 γ} => X.w536674 (M := M) hM h2 γ.2
  let d : {γ : w467740 (g + r) // w419489 γ} → (w529675 g M ≃ w529675 g M) × (w247873 g r M → ZMod (4 * M)) := fun γ => (π γ, fun k => n γ k)
  refine ⟨Finset.univ.image fun t => (Function.invFun d t).1, fun γ h => ⟨fun δ hδ => ?_, ?_⟩⟩
  · obtain ⟨h1, h3⟩ := (X.w400932 δ).1 hδ
    have hi := X.w208700 h
    refine (X.w400932 _).2 ⟨X.w698765 (X.w698765 h h1) hi, fun T hT => ?_⟩
    have hT' := X.w893910 hi hT
    have := X.w626171 hM h2 h hT' (X.w893910 h1 hT') (h3 _ hT')
    rwa [← X.w963817 h hi hT, mul_inv_cancel, X.v834731, ← X.w963817 h h1 hT',
      ← X.w963817 (X.w698765 h h1) hi hT] at this
  · have e : d (Function.invFun d (d ⟨γ, h⟩)) = d ⟨γ, h⟩ := Function.invFun_eq ⟨_, rfl⟩
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (d ⟨γ, h⟩)), ?_⟩
    generalize Function.invFun d (d ⟨γ, h⟩) = γ' at e
    have hi := X.w208700 γ'.2
    refine ⟨γ'.2, (X.w400932 _).2 ⟨X.w698765 hi h, fun T hT => ?_⟩⟩
    obtain ⟨s, hs, w410163⟩ := H ⟨γ, h⟩ T hT
    obtain ⟨s', hs', es'⟩ := H γ' T hT
    have := X.w626171 hM h2 hi (X.w893910 γ'.2 hT) (X.w893910 h hT) ⟨s / s', div_ne_zero hs hs', funext fun ⟨o, k⟩ => by
      obtain ⟨k, rfl⟩ := (π γ').surjective k
      obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrArg Prod.snd e) (o, k))
      have e2 : ex (n ⟨γ, h⟩ (o, k) / (4 * M)) = ex (n γ' (o, k) / (4 * M)) := by
        rw [sub_eq_iff_eq_add.1 hq, ← one_mul (ex (n γ' (o, k) / _)), ← w158689 q, ← w958366]
        congr 1
        push_cast; field_simp
      rw [Pi.smul_apply, es' (o, k), show π γ' = π ⟨γ, h⟩ from congrArg Prod.fst e, w410163 (o, k), e2, smul_eq_mul]
      field_simp⟩
    rwa [← X.w963817 hi γ'.2 hT, inv_mul_cancel, X.v834731, ← X.w963817 hi h hT] at this

theorem mono {c₀ : ℝ} {𝒯 : Finset (Finset (w529675 g M))} (hG : w767388 g M c₀ 𝒯) : ∃ e : ℕ, 0 < e ∧ ∀ γ : w467740 (g + r), w419489 γ →
    ∃ (π : w570889 r → w529675 g M ≃ w529675 g M) (ζ : w247873 g r M → ℂ), (∀ k, ζ k ^ e = 1) ∧ (∀ o, π o = π none) ∧
      ∀ T ∈ w982834 g r, ∃ s : ℂ, s ^ (2 * e) = (den γ.1 T).det ^ e ∧
        ∀ k, co M (v089970 γ.1 T) (k.1, π k.1 k.2) = s * ζ k * co M T k := by
  classical
  have hM := hG.w441847.1
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hζ : ∀ n : ℤ, ex (n / (4 * M)) ^ (8 * M ^ 2) = 1 := fun n => by
    rw [w118667, ← w158689 (2 * M * n)]
    congr 1
    push_cast; field_simp; ring
  refine ⟨8 * M ^ 2 * Fintype.card (Equiv.Perm (w529675 g M)), by positivity, fun γ h => ?_⟩
  obtain ⟨π, n, H⟩ := X.w536674 hM (dvd_trans ⟨2, rfl⟩ hG.w441847.2.1) h
  refine ⟨fun _ => π, _, fun k => by rw [pow_mul, hζ (n k), one_pow], fun _ => rfl, fun T hT => ?_⟩
  obtain ⟨s, -, w410163⟩ := H T hT
  refine ⟨s, ?_, w410163⟩
  obtain ⟨-, γ₀, b, c, e0, e⟩ := (X.w066881 g r).2.2.1 γ h
  obtain ⟨π', ζ', w617143, -, H'⟩ := hG.base.mono γ₀
  obtain ⟨s', hs', es'⟩ := H' (v918804 T) hT.2
  let ρ : Equiv.Perm (w529675 g M) := π.trans π'.symm
  have h1 : ∀ i, s' ^ (8 * M ^ 2) * w814753 M (v918804 T) (ρ i) ^ (8 * M ^ 2) =
      s ^ (8 * M ^ 2) * w814753 M (v918804 T) i ^ (8 * M ^ 2) := fun i => by
    have := w410163 (none, i)
    rw [w521492 (X.w893910 h hT).1, w521492 hT.1, (X.w726765 h e hT).1, ← π'.apply_symm_apply (π i), es'] at this
    have := congrArg (· ^ (8 * M ^ 2)) this
    simp only [mul_pow, w617143, hζ, mul_one] at this
    exact this
  have h2 : ∀ (j : ℕ) i, (s' ^ (8 * M ^ 2)) ^ j * w814753 M (v918804 T) ((ρ ^ j) i) ^ (8 * M ^ 2) =
      (s ^ (8 * M ^ 2)) ^ j * w814753 M (v918804 T) i ^ (8 * M ^ 2) := fun j i => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ' ρ, Equiv.Perm.mul_apply, pow_succ _ j, mul_assoc, h1, mul_left_comm, ih, pow_succ' _ j,
        mul_assoc]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.a2 g M 𝒯 hG.w441847).2.2.2.1 (v918804 T) hT.2)
  have h3 := h2 (Fintype.card (Equiv.Perm (w529675 g M))) i
  rw [pow_card_eq_one, Equiv.Perm.one_apply] at h3
  rw [(X.w894543 g r).2.2.1 γ h, ← e0, pow_mul _ (8 * M ^ 2), ← hs', mul_comm 2, pow_mul, pow_mul s,
    ← mul_right_cancel₀ (pow_ne_zero _ hi) h3, ← pow_mul, ← pow_mul, ← pow_mul]
  congr 1; ring

end v479324

end w228282.B
