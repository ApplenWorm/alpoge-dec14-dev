import P.M91064
import P.M95536

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w769078
open Matrix w810138 v747052
open W (w039537 w093127 w997872 w409063 Pair w921278)
open w926680 (w576462 w806956 w770535 w300119 w775528 v153280 w367322 v405171 w277309)
variable {m g g' X Y B : ℕ} {D : w063846} {ρ : Fin D.n → w427199 m ℚ} {ψ a e' e₂ : w427199 m ℚ} {z : w427199 m ℝ} {t : Fin 2 → w427199 D.n ℚ} {e : Fin 2 → w427199 m ℚ}
  {x x' y : w295602 D.n ℝ} {q : ℚ} {i : Fin 2} {l l' : w427199 D.n ℚ} {S T : Matrix (w613553 g) (Fin m ⊕ w613553 g') ℚ}
  {S' T' : Matrix (Fin m ⊕ w613553 g') (w613553 g) ℚ} {σ : w300491 g'} {h k : w427199 D.n ℝ}
variable (R : w765278 ρ ψ a z y t e X q) (V : v080436 ρ ψ a e' z e y q i l) (F : w664428 ψ e' S S') (hσ : σ ∈ w499241 g')
include R
theorem w526941 {A : w427199 m ℝ} (u : A * w093127 a = w093127 a * A) (v : ∀ x, A * v647467 ρ x = v647467 ρ (k *ᵥ x) * A) (w : w062698 ρ ψ a h (e i) e')
    (w' : w062698 ρ ψ a (k * h) (e i) e₂) : w093127 e₂ * A = A * w093127 e' := by
  have p := R.pair.1
  obtain ⟨A₁, a1, w747348⟩ := w
  obtain ⟨A₂, a2, w583709⟩ := w'
  have w399631 := (w890894 p a2).2.1
  obtain ⟨c, hc⟩ : ∃ c, A₂ * c = A * A₁ := ⟨A₂⁻¹ * (A * A₁), by rw [← mul_assoc, w399631, one_mul]⟩
  have U := IsUnit.of_mul_eq_one _ w399631
  have := w542506 ((w083786 _ _).symm.trans ((congrArg w093127 (p.inv i).2.2.2.2.2.1.symm).trans (w083786 _ _))) (w433392 (A := c) R.w051283
    (U.mul_left_cancel (by rw [← mul_assoc, hc, mul_assoc, a1.2.1, ← mul_assoc, u, ← mul_assoc, a2.2.1, mul_assoc, mul_assoc, hc]))
    fun x => U.mul_left_cancel (by
      rw [← mul_assoc, hc, mul_assoc, a1.2.2, ← mul_assoc, v, ← mul_assoc, a2.2.2, mul_assoc, mul_assoc, hc, mulVec_mulVec]))
  exact (IsUnit.of_mul_eq_one _ (w890894 p a1).2.1).mul_right_cancel (by
    rw [mul_assoc, ← hc, ← mul_assoc, w583709, mul_assoc, this, ← mul_assoc, hc, mul_assoc, mul_assoc, w747348])
include V F hσ
theorem w868153 (V' : v080436 ρ ψ a e₂ z e y q i l') (F' : w664428 ψ e₂ T T') (hx : x ∈ w409063 D (w093127 l)) (hx' : k *ᵥ x ∈ w409063 D (w093127 l')) (d : w806956 Y T)
    (d' : w806956 Y S') (b : w806956 Y e') {A : w427199 m ℤ} (o : A.det ≠ 0) (s : (ψ⁻¹ * (w684624 A)ᵀ * ψ * w684624 A).trace + (g' + g' : ℕ) ≤ Y)
    (u : w684624 A * a = a * w684624 A) (v : ∀ x, w093127 (w684624 A) * v647467 ρ x = v647467 ρ (k *ᵥ x) * w093127 (w684624 A)) (w : w062698 ρ ψ a h (e i) e')
    (w' : w062698 ρ ψ a (k * h) (e i) e₂) (hB : (Y + 2) ^ 3 ≤ B) : ∃ φ, w367322 B (v833724 ρ z S S' σ x) (v833724 ρ z T T' σ (k *ᵥ x)) φ := by
  have p := R.pair.1
  have w470140 : w806956 1 (w684624 A) := w204939.2 ⟨1, one_pos, le_rfl, by rw [Nat.cast_one, one_smul]; exact w476996 A⟩
  replace o : IsUnit (w684624 A).det := ((Int.cast_det A).symm.trans_ne (Int.cast_ne_zero.2 o)).isUnit
  generalize w684624 A = A at *
  replace u := (w083786 _ _).symm.trans ((congrArg w093127 u).trans (w083786 _ _))
  have c : e₂ * A = A * e' := w823840 ((w083786 _ _).trans ((w526941 R u v w w').trans (w083786 _ _).symm))
  have j : w093127 A * w269734 ρ z x = w269734 ρ z (k *ᵥ x) * w093127 A := by
    simp only [w269734, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, v, w542506 u p.cm.2.2.2.2.2.1]
  have w934057 : w325014 ψ A (ψ⁻¹ * Aᵀ * ψ) := by rw [w325014, mul_assoc, mul_nonsing_inv_cancel_left _ _ p.cm.2.1.isUnit]
  have w382967 := (V.mv x hx).2.2.1
  have tr := v804236 (w603763 R hx.1) (w603763 R hx'.1) (w316233 j) w934057.r ((w083786 _ _).symm.trans (congrArg w093127 V.id.1)) V.id.2.1.r
    (w382967.smul_right _).exp_right
  rw [← w083786, ← w083786, w908488, w908488, Rat.cast_le] at tr
  refine ⟨_, w563042 R V F hσ V' F' hσ hx hx' d d' (φ := fromBlocks (A * e') 0 0 1) (φ' := fromBlocks A⁻¹ 0 0 1)
    (w046473 (one_mul Y ▸ w130238 w470140 b) w617143) (by simp [fromBlocks_multiply, nonsing_inv_mul_cancel_left _ _ o])
    (by simp [fromBlocks_multiply, ← c, ← mul_assoc, V'.id.1]) (by simp [fromBlocks_multiply, mul_assoc, V.id.1]) ?_
    ((w934057.mul V.id.2.1).w283160 w325014.v122109) (le_trans ?_ ((add_le_add_left tr _).trans s)) hB⟩
  · rw [show v054026 (fromBlocks (A * e') 0 0 (1 : v460876 g' ℚ)) = fromBlocks (w093127 (A * e')) 0 0 1 by simp [fromBlocks_map, w093127], w083786]
    simp [fromBlocks_multiply, mul_assoc, w382967.eq, ← mul_assoc (w093127 A), j]
  · rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, mul_one, w188015, trace_one, Fintype.card_sum, Fintype.card_fin]
    rw [mul_assoc e', trace_mul_comm e', mul_assoc, mul_assoc A, V.id.1, ← mul_assoc]
theorem v709014 (d : w806956 Y S) (d' : w806956 Y S') {A : Set (w295602 D.n ℝ)} (hA : A ⊆ w409063 D (w093127 l)) {d₀ : ℕ} (d0 : 0 < d₀)
    (w986635 : ∀ (N : ℕ) (G : w427199 m ℤ), 0 < N → ∀ x ∈ A, ∀ x' ∈ A, w217210 (d₀ * N) G 1 → (w684624 G)ᵀ * ψ * w684624 G = ψ → w684624 G * (1 - e') = 1 - e' →
      w093127 (w684624 G) * (w269734 ρ z x * w093127 e') = w269734 ρ z x' * w093127 e' * w093127 (w684624 G) → ∃ γ ∈ D.w499190 N, w277309 γ * l = l * w277309 γ ∧ w581521.v089970 γ '' A = A ∧
        w581521.v089970 γ x = x' ∧ ∀ y, w039537 l y = y → w093127 (w684624 G) * (w269734 ρ z y * w093127 e') = w269734 ρ z (w581521.v089970 γ y) * w093127 e' * w093127 (w684624 G)) :
    ∃ d ≤ d₀ * (Y * Y) * (8 * g' + 1), v405171 D l (v833724 ρ z S S' σ) D.w499190 A d := by
  obtain ⟨n, n0, n1, w570428, w074350⟩ := w065621 d d'
  refine ⟨d₀ * n * (8 * g' + 1), by gcongr, by positivity, fun N w314287 _ x hx x' hx' δ cg w => ?_⟩
  have G : w664428 (w093127 ψ) (w093127 e') (v054026 S) (v054026 S') := F.map (Rat.castHom ℝ)
  have ok := fun {y} => w493175 (x := y) R V F hσ
  have ac : ∀ τ ∈ w499241 g, w810138.v089970 δ.1 τ ∈ w499241 g ∧ v054026 (w684624 δ.1) * w040329 τ = w040329 (w810138.v089970 δ.1 τ) * v054026 (w684624 δ.1) := fun τ h =>
    (show w994896.w093127 δ.1 = v054026 (w684624 δ.1) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm) ▸ w994896.w093076 w465531 δ h
  have c1 := (ac _ (ok (hA hx)).1).2
  rw [← w] at c1
  choose K hK using cg
  have eK : w684624 δ.1 - 1 = ((d₀ * N * (8 * g' + 1) : ℕ) : ℚ) • (n : ℚ) • w684624 (of K) := Matrix.ext fun a b => by
    have := congrArg (Int.cast : ℤ → ℚ) (hK a b)
    simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply, map_apply, of_apply, smul_eq_mul, eq_intCast] at this ⊢
    push_cast at this ⊢
    rw [this]; ring
  have sp : (w684624 δ.1)ᵀ * J (Fin g) ℚ * w684624 δ.1 = J (Fin g) ℚ := by
    rw [← map_J _ (Int.castRingHom ℚ), ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, SymplecticGroup.mem_iff'.1 δ.2]
  have w136914 : w684624 δ.1 * w684624 δ⁻¹.1 = 1 := Matrix.map_mul.symm.trans (by
    rw [show δ.1 * δ⁻¹.1 = 1 from congrArg Subtype.val (mul_inv_cancel δ), Matrix.map_one _ (map_zero _) (map_one _)])
  generalize w684624 δ⁻¹.1 = Δ' at w136914
  generalize w684624 δ.1 = Δ at *
  have w934057 : w325014 (J (Fin g) ℚ) Δ Δ' := by rw [w325014, ← congrArg (· * Δ') sp, mul_assoc, w136914, mul_one]
  obtain ⟨ε, hε⟩ : ∃ ε, ε = w456816 S S' (0, 1) := ⟨_, rfl⟩
  have ae : w325014 (J (Fin g) ℚ) ε ε := hε ▸ F.v179057 F (w325014.w283160 (M := 0) (M' := 0) (by simp [w325014]) w325014.v122109)
  have w654577 : (ε * ε).trace = 2 * g' := by rw [hε, w668482 F, w169632 F]; simp [two_mul]
  have w959335 : Z ((n : ℚ) • ε) := hε ▸ w570428 _ (Z.w283160 (fun _ _ => zero_mem _) w617143)
  have ce : ∀ y ∈ A, ∀ y' ∈ A, v054026 ε * w040329 (v833724 ρ z S S' σ y) = w040329 (v833724 ρ z S S' σ y') * v054026 ε := fun y u y' v => by
    rw [(ok (hA u)).2, (ok (hA v)).2, hε, v054026, w857362, w668482 G, w668482 G, Matrix.map_zero _ (map_zero _),
      Matrix.map_one _ (map_zero _) (map_one _), zero_mul, zero_mul, mul_zero, one_mul, mul_one]
  have lt : 4 * (2 * g' : ℚ) < ((d₀ * N * (8 * g' + 1) : ℕ) : ℚ) ^ 2 := by
    have : 8 * g' + 1 ≤ d₀ * N * (8 * g' + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    exact_mod_cast (by nlinarith : 4 * (2 * g') < (d₀ * N * (8 * g' + 1)) ^ 2)
  have e1 : Δ * ε = ε := small (ok (hA hx)).1 (ok (hA hx')).1 (by
      rw [v054026, Matrix.map_mul, mul_assoc, ce x hx x hx, ← mul_assoc, c1, mul_assoc]) (ce x hx x' hx')
    (by rw [← sub_one_mul, eK, smul_mul_assoc, smul_mul_assoc, ← mul_smul_comm]) ((w476996 _).mul w959335) (by
      rw [w659925 (w934057.mul ae), mul_assoc, ← mul_assoc Δ', mul_eq_one_comm.1 w136914, one_mul, w654577]) (by rw [w659925 ae, w654577]) lt
  have e2 : ε * Δ = ε := small (ok (hA hx)).1 (ok (hA hx')).1 (by
      rw [v054026, Matrix.map_mul, mul_assoc, c1, ← mul_assoc, ce x' hx' x' hx', mul_assoc]) (ce x hx x' hx')
    (by rw [← mul_sub_one, eK, mul_smul_comm, mul_smul_comm, ← smul_mul_assoc]) (w959335.mul (w476996 _)) (by
      rw [w659925 (ae.mul w934057), ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, w136914, one_mul, w654577]) (by rw [w659925 ae, w654577]) lt
  obtain ⟨g₀, b, c, f, hg⟩ : ∃ g₀ b c f, S' * Δ * S = fromBlocks g₀ b c f := ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  have s1 : ε * S = S * fromBlocks (0 : w427199 m ℚ) 0 0 (1 : v460876 g' ℚ) := by
    rw [hε, w416130, Matrix.mul_assoc, F.e, Matrix.mul_assoc]; simp [fromBlocks_multiply]
  have s2 : S' * ε = fromBlocks (0 : w427199 m ℚ) 0 0 (1 : v460876 g' ℚ) * S' := by
    rw [hε, w416130, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.e]; simp [fromBlocks_multiply]
  have f1 : fromBlocks g₀ b c f * fromBlocks (0 : w427199 m ℚ) 0 0 (1 : v460876 g' ℚ) = fromBlocks e' 0 0 1 * fromBlocks (0 : w427199 m ℚ) 0 0 (1 : v460876 g' ℚ) := by
    rw [← hg, ← F.e, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← s1, ← Matrix.mul_assoc Δ, e1]
  have f2 : fromBlocks (0 : w427199 m ℚ) 0 0 (1 : v460876 g' ℚ) * fromBlocks g₀ b c f = fromBlocks (0 : w427199 m ℚ) 0 0 (1 : v460876 g' ℚ) * fromBlocks e' 0 0 1 := by
    rw [← hg, ← F.e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← s2, Matrix.mul_assoc S' ε, e2]
  have w207706 : fromBlocks g₀ b c f * fromBlocks e' 0 0 1 = fromBlocks g₀ b c f := by rw [← hg, Matrix.mul_assoc, F.v153197]
  have w816711 : fromBlocks e' 0 0 1 * fromBlocks g₀ b c f = fromBlocks g₀ b c f := by
    rw [← hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.r]
  have w337210 : (fromBlocks g₀ b c f)ᵀ * fromBlocks ψ 0 0 (-J (Fin g') ℚ) * fromBlocks g₀ b c f =
      fromBlocks ψ 0 0 (-J (Fin g') ℚ) * fromBlocks e' 0 0 1 := by
    rw [← hg, ← F.e, transpose_mul, transpose_mul, Matrix.mul_assoc Sᵀ, Matrix.mul_assoc Δᵀ, F.a, ← Matrix.mul_assoc _ S',
      ← neg_neg (_ * S'), ← F.b, ← congrArg (fun M => -(Sᵀ * M) * S) sp]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc S S', F.i, Matrix.one_mul]
  have w182488 : Δ = S * fromBlocks g₀ b c f * S' := by
    rw [← hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.i, Matrix.one_mul, Matrix.mul_assoc, F.i, Matrix.mul_one]
  obtain ⟨K₁, w456038⟩ := Z.ex (A := ((n : ℚ) • (S' * w684624 (of K) * S)).toBlocks₁₁) fun a b => w074350 _ (w476996 _) _ _
  have w544219 : w684624 (1 + (d₀ * N * (8 * g' + 1)) • K₁) = g₀ + (1 - e') := by
    have := congrArg (fun M => (S' * M * S).toBlocks₁₁) eK
    simp only [Matrix.mul_sub, Matrix.sub_mul, hg, Matrix.mul_one, F.e, Matrix.mul_smul, Matrix.smul_mul] at this
    rw [add_sub_left_comm, show g₀ - e' = ((d₀ * N * (8 * g' + 1) : ℕ) : ℚ) • w684624 K₁ from w456038 ▸ this, Nat.cast_smul_eq_nsmul]
    exact (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans (by rw [map_one, map_nsmul]; rfl)
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul,
    fromBlocks_inj] at f1 f2 w207706 w816711
  obtain ⟨-, rfl, -, rfl⟩ := f1
  obtain ⟨-, -, rfl, -⟩ := f2
  replace w337210 : g₀ᵀ * ψ * g₀ = ψ * e' := by simpa [fromBlocks_multiply, fromBlocks_transpose] using w337210
  have w221971 := V.id.1
  have g1 : w093127 g₀ * w093127 e' = w093127 g₀ := (w083786 _ _).symm.trans (congrArg w093127 w207706.1)
  have g2 : w093127 e' * w093127 g₀ = w093127 g₀ := (w083786 _ _).symm.trans (congrArg w093127 w816711.1)
  have eq : ∀ y ∈ w409063 D (w093127 l), ∀ y' ∈ w409063 D (w093127 l), v054026 Δ * w040329 (v833724 ρ z S S' σ y) = w040329 (v833724 ρ z S S' σ y') * v054026 Δ ↔
      w093127 (g₀ + (1 - e')) * (w269734 ρ z y * w093127 e') = w269734 ρ z y' * w093127 e' * w093127 (g₀ + (1 - e')) := fun y u y' v => by
    have c := (V.mv y u).2.2.1.eq
    rw [(ok u).2, (ok v).2, w182488, ← w416130, v054026, w857362, w668482 G, w668482 G, Matrix.map_one _ (map_zero _) (map_one _), one_mul, mul_one,
      w677304 G, show g₀.map (Rat.castHom ℝ) = w093127 g₀ from rfl, g1, mul_assoc (w269734 ρ z y'), g2, ← mul_assoc, g2, mul_assoc (w093127 g₀), ← c, ← mul_assoc,
      ← mul_assoc (w093127 (_ + _)), mul_assoc (w269734 ρ z y'), ← w083786 (_ + _), ← w083786 _ (_ + _), add_mul, mul_add, sub_mul, mul_sub, w221971, w207706.1,
      w816711.1, one_mul, mul_one, sub_self, add_zero, g1, ← mul_assoc (w093127 e'), (V.mv y' v).2.2.1.eq, mul_assoc, mul_assoc, ← mul_assoc (w093127 e'),
      g2, g1]
  obtain ⟨γ, m1, w066881, w894543, w258653, w743280⟩ := w986635 N _ w314287 x hx x' hx' (fun a b => ⟨(8 * g' + 1) * K₁ a b, by
      rw [add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]; push_cast; ring⟩) (by
      rw [w544219, transpose_add, add_mul, (w325014.v122109.v121055 V.id.2.1 :), add_mul, mul_add, w337210, ← w816711.1, transpose_mul, mul_assoc g₀ᵀ, V.id.2.1]
      simp [mul_assoc, mul_add, mul_sub, sub_mul, w221971, ← mul_assoc e' e'])
    (by rw [w544219, add_mul, mul_sub, w207706.1, mul_one, sub_self, zero_add, (IsIdempotentElem.one_sub w221971).eq])
    (w544219 ▸ (eq x (hA hx) x' (hA hx')).1 c1)
  refine ⟨γ, m1, w066881, w894543, w258653, fun y u => ?_⟩
  have v : w581521.v089970 γ y ∈ w409063 D (w093127 l) := ⟨(((L.w229411 D N).1 γ).1 m1).1.2.le ⟨y, u.1, rfl⟩, show w039537 l _ = _ by
    rw [← w725121.w590317, ← w725121.w528135, ← w066881, w725121.w528135, show w039537 l y = y from u.2]⟩
  exact (w550940 g).2.1 (ok v).1 (ac _ (ok u).1).1 (((IsUnit.of_mul_eq_one _ w136914).map (Rat.castHom ℝ).mapMatrix).mul_right_cancel
    (((eq y u _ v).2 (w544219 ▸ w743280 y u.2)).symm.trans (ac _ (ok u).1).2))

end w581521.w569026.w769078
