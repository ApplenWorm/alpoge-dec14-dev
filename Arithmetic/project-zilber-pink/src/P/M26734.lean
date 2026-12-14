import P.M86397

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w559729
open Matrix
open w692049 (w555103)
variable {n l p N M : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k c G G' Γ Γ' : w427199 n A} {Z : w295602 n A} {φ : A →+* A}

theorem w602365 {I J : Ideal A} (h : ∀ a ∈ I, (p : A) * φ a ∈ J) (P : w427199 n A) {v v' : w295602 n A} (e : ∀ i, v i - v' i ∈ I) :
    Ideal.Quotient.mk J ∘ ((p : A) • φ ∘ (P *ᵥ v)) = Ideal.Quotient.mk J ∘ ((p : A) • φ ∘ (P *ᵥ v')) := funext fun i =>
  Ideal.Quotient.eq.2 (by
    have := h _ (sum_mem fun j (_ : j ∈ Finset.univ) => I.mul_mem_left (P i j) (e j))
    simp only [mul_sub, Finset.sum_sub_distrib, map_sub] at this
    exact this)

namespace w161820
variable (E : w161820 H μ A)
include E
theorem w549671 (a : w102026 p H μ Λ G) : w938593 p H Λ 1 G := by
  obtain ⟨g, a, rfl⟩ := a
  exact w262505 (N := 1) ⟨fun x => (pow_one (p : A)).symm ▸ E.w462013 x, ⟨_, E.w020439⟩, w752984 (H := H) (S := Λ) Λ.zero_mem _⟩ (w275190 a)
theorem w477392 (a : w102026 p H μ Λ G) (N : ℕ) : w938593 p H Λ N (w072818 φ G N) := by
  induction N with
  | zero => exact w275190 w835229
  | succ N ih => exact w262505 (w049925 ih φ) (E.w549671 a)
theorem w123412 (a : Pair p H μ Λ φ N G G' Γ) : Pair p H μ Λ φ (2 * N) G (G'.map (φ ^ N : A →+* A)) (w684781 φ G Γ N) :=
  ⟨⟨a.wn.1, w215020 a.wn.2 _⟩, two_mul N ▸ w262505 (w049925 a.up _) (E.w477392 a.wn.1 N),
    w040872 (G' := G.map (φ ^ N : A →+* A)) (w522480 N).symm (w796729 a.w067924 _ ((pow_succ' φ N).symm.trans (pow_succ φ N)))⟩
theorem w928463 (r : IsRegular (p : A)) (a : w938593 p H Λ N Γ) (b : w925180 H (-μ) Γ) : w135607 H μ Λ (Γ *ᵥ E.h - (p : A) ^ N • E.h) := by
  have s : w734571 H Λ E.h := fun i h => by rw [show H.wt i = 0 from E.w337343 i h]; exact Λ.zero_mem
  have := E.w743629 (S := {s | s ⬝ᵥ μ < 0}) ((w801746.1 b).v193183 _ (w499337 r a) (k := ad H.L A (Γ *ᵥ E.h - (p : A) ^ N • E.h))
    (fun i j z => by
      rw [L.w550753, L.w758509, sub_mul, ← a.1, E.w371642, smul_mul_assoc, ← smul_sub, w601201, Matrix.smul_apply, Matrix.sub_apply,
        mul_diagonal, diagonal_mul] at z
      have h1 : H.wt i ⬝ᵥ μ ≠ H.wt j ⬝ᵥ μ := fun e => z (by rw [e, mul_comm, sub_self, smul_zero])
      have h2 := mt (b i j) fun e => z (by simp [e])
      simp only [Set.mem_setOf, sub_dotProduct, dotProduct_neg] at h2 ⊢
      omega) fun s a t (b : 0 ≤ t ⬝ᵥ (-μ)) => by
      simp only [Set.mem_setOf, add_dotProduct, dotProduct_neg] at a b ⊢
      omega)
  refine fun i z => ⟨?_, (sub_eq_add_neg (Γ *ᵥ E.h) _ ▸ (w467740.v481252 (H := H) (S := Λ) a.2.2 s fun _ s _ t => Λ.add_mem s t).add
    (s.smul _).v480196 :) i z⟩
  have : H.wt i ⬝ᵥ μ < 0 := this i z
  have := abs_le.1 (E.w i)
  omega
theorem w210525 (a : w231902 H Λ g) (b : w925180 H (-μ) g) (z : w135607 H μ Λ Z) : w135607 H μ Λ (g *ᵥ Z) := fun i e => by
  have : H.wt i ⬝ᵥ μ ≤ -1 := (w801746.1 b).v481252 (T := {s | s ⬝ᵥ μ = -1}) (U := {s | s ⬝ᵥ μ ≤ -1}) (fun i e => (z i e).1)
    (fun s (a : 0 ≤ s ⬝ᵥ (-μ)) t b => by
      simp only [Set.mem_setOf, add_dotProduct, dotProduct_neg] at a b ⊢
      omega) i e
  have := abs_le.1 (E.w i)
  exact ⟨by omega, w467740.v481252 (H := H) (S := Λ) (T := Λ) (U := Λ) a.2 (fun i e => (z i e).2) (fun _ s _ t => Λ.add_mem s t) i e⟩
theorem v791119 (r : IsRegular (p : A)) (a : w231902 H Λ g) (b : w925180 H (-μ) g) : ∃ Y, w135607 H μ Λ Y ∧ ∀ (c : A) Z, w135607 H μ Λ Z →
    (w237790 p H μ A * g) *ᵥ (c • E.h + Z) = (c * p) • E.h + (p : A) ^ 2 • (c • Y + g *ᵥ Z) := by
  have y := E.w928463 r (w275190 a) b
  have d : ∀ (s : ℤ) (x : w295602 n A), w734571 H {v | v ⬝ᵥ μ = s} x → w237790 p H μ A *ᵥ x = (p : A) ^ (1 - s).toNat • x := fun s x h =>
    funext fun i => by
      by_cases z : x i = 0
      · simp [w237790, mulVec_diagonal, z]
      · rw [w237790, mulVec_diagonal, show H.wt i ⬝ᵥ μ = s from h i z]; rfl
  rw [pow_zero, one_smul] at y
  refine ⟨_, y, fun c Z z => ?_⟩
  have e1 : w237790 p H μ A *ᵥ E.h = (p : A) ^ 1 • E.h := d 0 _ fun i e => (congrArg (· ⬝ᵥ μ) (E.w337343 i e)).trans (zero_dotProduct μ)
  have e2 : w237790 p H μ A *ᵥ _ = (p : A) ^ 2 • _ := d (-1) _ fun i e => (y i e).1
  have w694113 : w237790 p H μ A *ᵥ _ = (p : A) ^ 2 • _ := d (-1) _ fun i e => (E.w210525 a b z i e).1
  rw [mulVec_sub, e1] at e2
  rw [← mulVec_mulVec, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, w694113, eq_add_of_sub_eq e2]
  module
theorem v386819 (P : w590302 p A) (φ : A →+* A) (a : w102026 p H μ Λ G) (u : IsUnit (w644965 H μ G)) : ∃ k g, w231902 H Λ k ∧ w925180 H μ k ∧
    w231902 H Λ g ∧ w925180 H (-μ) g ∧ w697109 φ G (w237790 p H μ A * g) k := by
  classical
  obtain ⟨g, a, rfl⟩ := a
  have := P.2
  obtain ⟨Q, w087246, w105579⟩ : ∃ Q : w427199 n A, (∀ v, w135607 H (-μ) Λ (Q *ᵥ v)) ∧ ∀ v, w135607 H (-μ) Λ v → Q *ᵥ v = v :=
    ⟨diagonal fun i => if H.wt i ⬝ᵥ (-μ) = -1 ∧ H.wt i ∈ Λ then 1 else 0, fun v i e => by_contra fun c => e (by
      rw [mulVec_diagonal, ite_eq_right c, zero_mul]), fun v h => funext fun i => by
      by_cases z : v i = 0
      · rw [mulVec_diagonal, z, mul_zero]
      · rw [mulVec_diagonal, ite_eq_left (h i z), one_mul]⟩
  have lo : ∀ v, w135607 H (-μ) Λ (φ ∘ (Q *ᵥ v)) := fun v => w734571.map (S := {s | s ⬝ᵥ (-μ) = -1 ∧ s ∈ Λ}) (w087246 v) φ
  have w109143 : ∀ v, w231902 H Λ (ex H ((p : A) • φ ∘ (Q *ᵥ v)) * g) := fun v =>
    w939312 (E.v480196.w107602 (w734571.smul (S := {s | s ⬝ᵥ (-μ) = -1 ∧ s ∈ Λ}) (lo v) _)) a
  have un : ∀ v, IsUnit (v879687 H (-μ) (ex H ((p : A) • φ ∘ (Q *ᵥ v)) * g)) := fun v =>
    E.v480196.w658578 (IsAdicComplete.le_jacobson_bot (Ideal.span {(p : A)})) (by
      rw [Matrix.map_mul, E.w477719, show Ideal.Quotient.mk _ ∘ ((p : A) • φ ∘ (Q *ᵥ v)) = 0 from funext fun i =>
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)), w287139, one_mul, ← w745825]
      exact ((isUnit_iff_isUnit_det _).2 (w963761 (g := g) ▸ u)).map (RingHom.mapMatrix _))
  choose T hT using fun v => (E.v480196.w641148 (w109143 v) (un v)).exists
  obtain ⟨v, e, -⟩ := v062926 (Ideal.span {(p : A)}) (fun v => -T v) fun k v v' h i => by
    have m := fun v => And.intro (w734571.map (S := {s | s ⬝ᵥ (-μ) = -1 ∧ s ∈ Λ}) (hT v).1 (Ideal.Quotient.mk (Ideal.span {(p : A)} ^ (k + 1))))
      (w384863 (hT v).2 (Ideal.Quotient.mk (Ideal.span {(p : A)} ^ (k + 1))))
    have b := (E.v480196.map (Ideal.Quotient.mk (Ideal.span {(p : A)} ^ (k + 1)))).w641148 (w179757 (w109143 v') _)
      (w212768 (un v') (Ideal.Quotient.mk _))
    simp only [Matrix.map_mul, E.w477719] at m b
    have m1 := m v
    rw [w602365 (fun a h => by
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h ⊢
      rw [pow_succ']
      exact mul_dvd_mul_left _ (by simpa using map_dvd φ h)) Q h] at m1
    exact neg_sub_neg (T v i) (T v' i) ▸ Ideal.Quotient.eq.1 (congrFun (b.unique (m v') m1) i)
  have z : w135607 H (-μ) Λ v := e ▸ w734571.v480196 (S := {s | s ⬝ᵥ (-μ) = -1 ∧ s ∈ Λ}) (hT v).1
  have t := hT v
  have w109143 := w109143 v
  have lo := lo v
  rw [neg_eq_iff_eq_neg.1 e] at t
  rw [w105579 v z] at t w109143 lo
  have s : w467740 H (v585129 μ) (ad H.L A v) := w734571.ad fun i e => show 0 ≤ _ ⬝ᵥ μ by
    have := (z i e).1
    rw [dotProduct_neg] at this; omega
  refine ⟨ex H v, _, E.v480196.w107602 z, w801746.2 (((w752984 (v585129 μ).zero_mem _).add s).add (w467740.smul (sq (ad H.L A v) ▸
    s.mul s fun _ s _ t => (v585129 μ).add_mem s t) _)), w939312 w109143 (E.v480196.w107602 t.1), t.2, ?_⟩
  rw [w697109, mul_assoc, mul_assoc, E.v480196.w881410 z, mul_one, E.w477719, ← mul_assoc, ← mul_assoc, E.w464134 lo]
theorem v388482 (P : w590302 p A) (a : w231902 H Λ g') (b : w925180 H (-μ) g) (b' : w925180 H (-μ) g')
    (c : w697109 φ (w237790 p H μ A * g) (w237790 p H μ A * g') Γ) (u : IsUnit g.det) : w925180 H (-μ) Γ := by
  have := P.2
  have e : w237790 p H μ A * (g' * Γ * g⁻¹) = Γ.map φ * w237790 p H μ A := by
    rw [← mul_assoc, ← mul_assoc, c, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ u]
  have k : ∀ k i j, H.wt i ⬝ᵥ (-μ) < H.wt j ⬝ᵥ (-μ) → (p : A) ^ k ∣ Γ i j := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have : w925180 H (-μ) ((g' * Γ * g⁻¹).map (Ideal.Quotient.mk (Ideal.span {(p : A) ^ (k + 1)}))) := fun i j h => by
        have e := congrFun₂ e i j
        have := abs_le.1 (E.w i); have := abs_le.1 (E.w j)
        obtain ⟨w, hw⟩ := ih i j h
        rw [dotProduct_neg, dotProduct_neg] at h
        obtain ⟨d, hd⟩ : ∃ d, (1 - H.wt j ⬝ᵥ μ).toNat = (1 - H.wt i ⬝ᵥ μ).toNat + (d + 1) :=
          ⟨(H.wt i ⬝ᵥ μ - H.wt j ⬝ᵥ μ - 1).toNat, by omega⟩
        rw [w237790, diagonal_mul, mul_diagonal, hd, pow_add, mul_left_comm, map_apply, hw, map_mul, map_pow, map_natCast] at e
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨φ w * p ^ d, ((P.1.pow _).left e).trans (by ring)⟩)
      have := w318516 (w318516 (w384863 (v165967 b' (w433939 a)) (Ideal.Quotient.mk _)) this) (w384863 b (Ideal.Quotient.mk _))
      rw [← Matrix.map_mul, ← Matrix.map_mul, mul_assoc, nonsing_inv_mul_cancel_right _ _ u,
        nonsing_inv_mul_cancel_left _ _ (w433939 a)] at this
      exact fun i j h => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (this i j h))
  exact fun i j h => IsHausdorff.haus (I := Ideal.span {(p : A)}) inferInstance _ fun m => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, sub_zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact k m i j h
theorem left {π : A} (r : IsRegular π) (j : π ∈ Ideal.jacobson ⊥) (a : w231902 H Λ k) (b : w925180 H μ k) (z : w135607 H μ Λ Z)
    (h : w925180 H μ (ex H (π • Z) * (k * Γ))) : ∃ Y, w135607 H μ Λ Y ∧ w925180 H μ (ex H (π • Y) * Γ) := by
  have x := w939312 (E.w107602 (w734571.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z π)) a
  obtain ⟨Y, ⟨y, e⟩, -⟩ := E.w100519 r j x fun i j c => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ((by
    rw [Matrix.map_mul, E.w477719, show Ideal.Quotient.mk _ ∘ (π • Z) = 0 from funext fun i =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)), w287139, one_mul]
    exact w384863 b _ : w925180 H μ ((ex H (π • Z) * k).map (Ideal.Quotient.mk (Ideal.span {π})))) i j c))
  have y' := w734571.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) y π
  refine ⟨-Y, w734571.v480196 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) y, ?_⟩
  have := w318516 (v165967 e (w433939 (w939312 x (E.w107602 y')))) h
  rwa [Matrix.mul_inv_rev, ← mul_assoc (ex H _) k, mul_assoc, nonsing_inv_mul_cancel_left _ _ (w433939 x),
    inv_eq_left_inv (E.w881410 y'), ← smul_neg] at this
end w161820

theorem w348426 (w603763 : w300258) : w875007 := w524127 fun p n _ H μ Λ _ hp _ E A _ φ N G G' γ P a => by
  have E := E A _ P.2 (Ideal.mem_span_singleton_self _)
  refine ⟨E.w123412 a, fun k _ h => ⟨w304167 h (w499337 P.1 a.up), (w318516 · h)⟩, ?_⟩
  rintro m ψ _ w315772 _ w ⟨g₀, α, α', β, β', rfl, h, e1, e2, rfl, w694113, rfl⟩
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton] at h
  obtain ⟨⟨a1, w802905⟩, ⟨a2, w538570⟩, ⟨a3, w179563⟩, w560602, w413218⟩ := h
  obtain ⟨⟨g, b, e⟩, g', b', rfl⟩ := a.wn
  obtain rfl := w771491 P.1 e
  have o : ∀ M : w427199 n A, (M.map MvPowerSeries.C).map (MvPowerSeries.constantCoeff : w413510 m A →+* A) = M := fun M => rfl
  have w033666 := w796729 a.w067924 MvPowerSeries.C (RingHom.ext w.2.2.2)
  have w574061 := congrArg (·.map ψ) e2
  have w727708 := congrArg (·.map MvPowerSeries.constantCoeff) w694113
  simp only [w697109, Matrix.map_mul, w449680, o, w538570, w413218, mul_one] at w694113 w033666 w574061 w727708
  refine ⟨⟨⟨⟨_, w939312 (w939312 (w860305 (w179757 a3 ψ)) (w179757 b _)) a1, rfl⟩, _, w939312 (w939312 (w179757 b' MvPowerSeries.C) a2) (w860305 w560602), ?_⟩,
    by simpa using w262505 (w275190 (p := p) w560602) (w049925 a.up _), ?_⟩, ?_, w727708, by rw [Matrix.map_mul, w413218, o, one_mul]⟩
  · rw [← mul_assoc, ← mul_assoc, ← w694113, mul_nonsing_inv_cancel_right _ _ (w433939 w560602)]
  · rw [w697109, ← mul_assoc, w694113, mul_assoc, e1, ← mul_assoc, w033666, Matrix.map_mul, ← mul_assoc _ (w237790 p H μ _) (_ * α), mul_assoc (β'.map ψ),
      w574061, mul_assoc _ (β.map ψ), mul_assoc (β.map ψ)⁻¹, mul_nonsing_inv_cancel_left _ _ (w433939 (w179757 a3 ψ))]
    simp only [mul_assoc]
  · have : (β.map ψ).map MvPowerSeries.constantCoeff = 1 := by
      rw [← Matrix.map_one φ (map_zero φ) (map_one φ), ← w179563]
      exact Matrix.ext fun i j => DFunLike.congr_fun (w037702 w603763 hp w) _
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, w449680, w769529 (w433939 (w179757 a3 ψ)), this, inv_one, one_mul, o, w802905, mul_one]
theorem v121985 : w869935 := w524127 fun p n _ H μ Λ _ _ _ E B _ φ N G G' Γ P l r a u u' => by
  have E := E B _ P.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨k, g, w456038, w475049, g1, g2, c⟩ := E.v386819 P φ a.wn.1 u
  obtain ⟨k', g', k1', w119288, w457809, w972280, c'⟩ := E.v386819 P φ a.wn.2 u'
  have b : Pair p H μ Λ φ N _ _ (k' * Γ * k⁻¹) := ⟨⟨⟨g, g1, rfl⟩, g', w457809, rfl⟩, w175277 k1' a.up (w860305 w456038),
    w040872 (w665366 c (w433939 w456038)) (w040872 a.w067924 c')⟩
  have e0 : w684781 φ (w237790 p H μ B * g) (k' * Γ * k⁻¹) N * k = k'.map (φ ^ N : B →+* B) * w684781 φ G Γ N := by
    rw [w684781, w684781, mul_assoc, w755115 c, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ (w433939 w456038),
      Matrix.map_mul, mul_assoc]
  generalize k' * Γ * k⁻¹ = Δ at b e0
  obtain ⟨V, v, hV⟩ : ∃ V, w135607 H μ Λ V ∧ Δ *ᵥ E.h = (p : B) ^ N • E.h + V :=
    ⟨_, E.w928463 P.1 b.up (E.v388482 P w457809 g2 w972280 b.w067924 (w433939 g1)), (add_sub_cancel _ _).symm⟩
  obtain ⟨Y, -, y⟩ := E.v791119 P.1 g1 g2
  obtain ⟨Y', -, y'⟩ := E.v791119 P.1 w457809 w972280
  have e := congrArg (· *ᵥ E.h) b.w067924
  have y := y 1 0 fun _ e => (e rfl).elim
  have hφ : Δ.map φ *ᵥ E.h = (p : B) ^ N • E.h + φ ∘ V := by
    rw [← E.w487169 φ E, w045393, hV]; ext i; simp
  rw [one_smul, add_zero] at y
  simp only [← mulVec_mulVec E.h (_ * g'), ← mulVec_mulVec E.h (Δ.map φ)] at e
  rw [hV, y' _ _ v, y, mulVec_add, mulVec_smul, mulVec_smul, hφ] at e
  choose W hW using fun i => v040221 l r (a := V i) ⟨((p : B) ^ N • Y' + g' *ᵥ V) i - (Δ.map φ *ᵥ ((1 : B) • Y + g *ᵥ 0)) i, P.1.left (by
    have := congrFun e i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp] at this ⊢
    linear_combination -this)⟩
  have it : ∀ j ≤ N, ∃ X, w135607 H μ Λ X ∧ w072818 φ (w237790 p H μ B * g') j *ᵥ Δ *ᵥ E.h = (p : B) ^ (N + j) • E.h + (p : B) ^ (2 * j + 1) • X :=
    fun j => by
    induction j with
    | zero => exact fun _ => ⟨W, fun i z => v i fun q => z (P.1.left.mul_left_eq_zero_iff.1 ((hW i).symm.trans q)), by
        rw [w072818, one_mulVec, hV, show V = (p : B) • W from funext hW]; simp⟩
    | succ j ih =>
      intro h
      obtain ⟨X, x, e⟩ := ih (by omega)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      obtain ⟨Y, w223984, y⟩ := E.v791119 P.1 (w179757 w457809 (φ ^ j)) (w384863 w972280 _)
      refine ⟨_, w734571.add (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) (w734571.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) w223984 ((p : B) ^ d)) (E.w210525 (w179757 w457809 (φ ^ j)) (w384863 w972280 _) x), ?_⟩
      rw [w522480, ← mulVec_mulVec, e, Matrix.map_mul, w449680, y _ _ (w734571.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) x _), mulVec_smul]
      module
  obtain ⟨X, x, e⟩ := it N le_rfl
  have x' := w734571.v480196 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) x
  have x'' := w734571.smul x' (p : B)
  rw [mulVec_mulVec, w755115 b.w067924, ← w684781] at e
  have U := (w262505 (w275190 (E.w107602 x'')) (E.w123412 b).up).1 E.h
  rw [← mulVec_mulVec, e, mulVec_add, mulVec_smul, mulVec_smul, E.w587601 x'', E.w018129 x'' x,
    show _ • (E.h + _) + _ = (p : B) ^ (0 + 2 * N) • E.h by module, L.w758509, smul_mul_assoc, E.w371642] at U
  refine E.left P.1 (v511422 P) (w179757 k1' (φ ^ N)) (w384863 w119288 _) x' ?_
  rw [← e0, ← mul_assoc]
  refine w318516 (fun i j h => ?_) w475049
  have := congrFun₂ (w766342 (P.1.pow _) U) i j
  obtain ⟨a1, a2⟩ := abs_le.1 (E.w i)
  obtain ⟨a3, w560602⟩ := abs_le.1 (E.w j)
  rw [w601201, mul_diagonal, diagonal_mul] at this
  generalize (ex H _ * w684781 φ _ Δ N : w427199 n B) i j = z at *
  generalize H.wt i ⬝ᵥ μ = s at *
  generalize H.wt j ⬝ᵥ μ = t at *
  have t2 := E.v224196
  interval_cases s <;> interval_cases t <;> push_cast at this <;>
    first | linear_combination this | linear_combination Ring.inverse 2 * this - z * t2

end w581521.w380013.w559729
