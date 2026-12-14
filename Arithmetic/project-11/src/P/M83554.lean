import P.M02009

noncomputable section
namespace w403962.w820376.w057328
open w357961 w357961.w560388.w846893 MvPolynomial w820376.v621234
  w820376.v621234.w047766 w820376.v621234.v349639
open w357961.w080701 (w702044)
open w612288

private theorem w949211 {a : ℕ} {G G' : ℕ → ℕ} (h : v155653 a G G') {g n t N : ℕ} (hN : N ≤ G g) :
    n * N * t ≤ G' (g + n + t) := by
  obtain ⟨⟨hmono, w350180⟩, w571671⟩ := h
  have hsq : ∀ y, y * y ≤ G y := fun y => by
    have h1 : y * y ≤ (a + y + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : (a + y + 2) ^ 2 ≤ (a + y + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num : 2 ≤ 10 ^ 2)
          (Nat.pow_le_pow_left (by omega) 2))
    exact h1.trans (h2.trans (w350180 y))
  have w759487 : id ≤ G := fun y => (Nat.le_mul_self y).trans (hsq y)
  have h1 : n * t ≤ G (g + n + t) :=
    (Nat.mul_le_mul (by omega : n ≤ g + n + t) (by omega : t ≤ g + n + t)).trans (hsq _)
  have h2 : N ≤ G (g + n + t) := hN.trans (hmono (by omega))
  have h4 : G (G (g + n + t)) ≤ G^[9] (g + n + t) := by
    rw [show G^[9] (g + n + t) = G^[7] (G^[2] (g + n + t)) by rw [← Function.iterate_add_apply]]
    exact Function.id_le_iterate_of_id_le w759487 7 (G^[2] (g + n + t))
  calc n * N * t = (n * t) * N := by ring
    _ ≤ G (g + n + t) * G (g + n + t) := Nat.mul_le_mul h1 h2
    _ ≤ G (G (g + n + t)) := hsq _
    _ ≤ G^[9] (g + n + t) := h4
    _ ≤ G' (g + n + t) := w571671 _

section Shift
variable {p : ℕ} [Fact p.Prime] {s n t : ℕ} {S : Type} [CommRing S] [Algebra (w702044 p) S]

private theorem w688478 (T : w300491 p (Fin s) S) (N : v129527 (w702044 p) fun _ : Fin s => n) :
    ev (w702044 p) _
        ((fun i => v621234.w047766.w584929 p S s n t (T i)) + v621234.w047766.w511317 p S
            s n t) N =
      Ideal.Quotient.mk _ (ev (w702044 p) _ (w300491.map C T + w317477 p _ S) N) := by
  have e : (fun i => v621234.w047766.w584929 p S s n t (T i)) + v621234.w047766.w511317 p
      S s n t =
      w300491.map (Ideal.Quotient.mkₐ (w702044 p) (v621234.w047766.w363190 p S s n t) :
        (v129527 S fun _ : Fin s => n) →+* v621234.w047766.w343906 p S s n t)
            (w300491.map C T + w317477 p _ S) := by
    rw [w300491.v984210]
    congr 1
  rw [e, ← w968919, Ideal.Quotient.mkₐ_eq_mk]

private theorem w964274 (T : w300491 p (Fin s) S) (N : v129527 (w702044 p) fun _ : Fin s => n)
    (J : v174850 fun _ : Fin s => n) :
    (ev (w702044 p) _ (w300491.map C T + w317477 p _ S) N).coeff J = ev (w702044 p) _ T (D p _ J N) := by
  classical
  rw [v393700 (w300491.map C T) (w317477 p _ S) N (s := insert J (w073250 p _ (w702044 p) N).support)
    (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
  · rw [v621234.w047766.w717205, map_monomial, map_one, v621234.w047766.w850502,
      coeff_C_mul, coeff_monomial]
    simp
  · intro I _ hI
    rw [v621234.w047766.w717205, map_monomial, map_one, v621234.w047766.w850502,
        coeff_C_mul, coeff_monomial]
    simp [hI]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h
end Shift

theorem w874520 : w135773 := by
  intro clear a G G' w424931 w518335 γ Φ _ _ s 𝓜 I n t g hvalid hn
  obtain ⟨w536946, hcomp, w700477⟩ := hvalid
  obtain ⟨N, w729139, hN⟩ := w518335 γ Φ Unit s 𝓜 I g w536946 hcomp w700477
  refine ⟨n * N * t, w949211 w424931 w729139, fun p _ c hc => ?_⟩
  obtain ⟨ρ, hρ, w799057⟩ := hN p (w702044 p) n (t + 1) c hn hc
  have w694965 : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ w271546 p _ (w702044 p) 1 ((N : ℝ) * v957260 p 1 J) :=
    fun f j hj J => (hρ f j hj).2 J
  have w141809 : ∀ (S : Type) [CommRing S] [Algebra (w702044 p) S] (T : w300491 p (Fin s) S)
      (Θ : WittVector p S)
      (v : w300491 p Φ S), w281707 𝓜 p c T Θ v → ∃ (w223361 : WittVector p (v621234.w047766.w343906 p S
          s n t))
        (v' : w300491 p Φ (v621234.w047766.w343906 p S s n t)),
        w281707 𝓜 p c
            ((fun i => v621234.w047766.w584929 p S s n t (T i)) + v621234.w047766.w511317
                p S s n t) w223361 v' ∧
        ∀ g, w759676.w931022 n (v' g) (v621234.w047766.w584929 p S s n t (v g) *
          v621234.w047766.w834502 ρ
              (fun g => v621234.w047766.w584929 p S s n t (v g))
                  (v621234.w047766.w511317 p S s n t) g) := by
    intro S _ _ T Θ v w167635
    have hc' : ∀ g, v621234.w047766.w584929 p S s n t (WittVector.map (algebraMap (w702044 p) S) (c
        g)) =
        WittVector.map (algebraMap (w702044 p) (v621234.w047766.w343906 p S s n t)) (c g) :=
            fun g => by
      ext j
      simp only [v621234.w047766.w584929, WittVector.map_coeff]
      exact (IsScalarTower.algebraMap_apply (w702044 p) S (v621234.w047766.w343906 p S s n t)
          _).symm
    have w180136 := v621234.w047766.w895456 𝓜 (v621234.w047766.w584929 p S s n t) w167635
    simp only [hc'] at w180136
    have w379503 : ∀ J' : v174850 fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ v957260 p 1 J' →
        ev (w702044 p) _ (v621234.w047766.w511317 p S s n t) (monomial J' 1) = 0 :=
            fun J' hJ' => by
      rw [v621234.w047766.w970789, map_monomial, map_one]
      exact Ideal.Quotient.eq_zero_iff_mem.2
          (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
    exact w799057 (v621234.w047766.w343906 p S s n t)
        (fun i => v621234.w047766.w584929 p S s n t (T i))
      (v621234.w047766.w511317 p S s n t) (v621234.w047766.w584929 p S s n t Θ)
          (fun f => v621234.w047766.w584929 p S s n t (v f)) w180136 w379503
  refine ⟨fun J P => w593185 p s n ρ J P, fun J w513829 => ⟨fun k P hP => ?_, ?_, ?_⟩⟩
  · have h := w040578 hn w694965 J w513829 hP
    refine w606670.2 fun b hb => ((w606670.1 h) b hb).trans ?_
    have hle : N * t ≤ n * N * t := by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hn
    push_cast
    have hle' : ((N * t : ℕ) : ℝ) ≤ ((n * N * t : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hle'
    linarith
  · intro η ψ ζ _ _ 𝒞 b E k P hP f
    obtain ⟨R, hR, w897961⟩ := hP f
    have hY := w148353 (s := s) hn w694965 𝒞 𝓜.inv b E f hR
    have hH : ∀ a, ((w595271 p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a ∈
        w271546 p _ (w702044 p) 1 ((N * t : ℕ) : ℝ) ∧ ((k : ℤ) * (p : ℤ) ^ (n - 1) <
                v621234.v349639.w724118 p a →
          ((w595271 p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a = 0) :=
      fun a => ⟨w606670.2 fun b hb => ((w606670.1 (hY J a).1) b hb).trans (by
        push_cast
        exact mul_le_mul_of_nonneg_left w513829 (Nat.cast_nonneg N)), (hY J a).2⟩
    obtain ⟨R', w480605, w619919⟩ := w608890 clear hn 𝒞 𝓜.inv f (N * t) k _ hH
    refine ⟨R', by rwa [← Nat.mul_assoc] at w480605, ?_⟩
    intro S _ _ T Θ v u w167635
    obtain ⟨w223361, v', w575759, hv'⟩ := w141809 S T Θ v w167635
    have w365541 := w897961 (v621234.w047766.w343906 p S s n t) _ w223361 v'
      (fun j => Units.map (v621234.w047766.w584929 p S s n t :
          WittVector p S →* WittVector p (v621234.w047766.w343906 p S s n t)) (u j)) w575759
    rw [w273736 v hv', w432634 hn 𝒞 𝓜.inv b E v u hv' f R, w985526,
      w985526, ← v621234.w047766.v642294, ← map_mul] at w365541
    have hcoeff := v621234.w047766.w485408 w365541 w513829
    rw [coeff_map, coeff_C_mul, coeff_map, RingHom.coe_coe, RingHom.coe_coe,
        w293538] at hcoeff
    have hh := (w536946 (WittVector p S) _ T Θ v (v621234.w047766.w843271 _ hc) w167635.1 w167635.2.1
        w167635.2.2).2.1 f.2
    have hinv : (v f.2).coeff 0 * (v (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
    have w462571 : (v f.2 ^ (n * N * t)).coeff 0 = (v f.2).coeff 0 ^ (n * N * t) := by
      simp only [← WittVector.constantCoeff_apply, map_pow]
    have hab : ((v f.2).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
        ((v (𝓜.inv f.2)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
      rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow,
          hinv, one_pow]
    change ev (w702044 p) _ v (w808088 p Φ n _) = _
    rw [hcoeff, w011551, w619919 S v u, w024867, WittVector.mul_coeff_zero, w462571]
    linear_combination (-((𝒞.w734346 b E v u f).coeff 0 ^ p ^ (n - 1) *
      w957468 n v (𝒞.w553362 𝓜.inv v u f)
          ((w595271 p s n 𝒞 𝓜.inv b E ρ f R).coeff J))) * hab
  · intro w856897 P P' w728137 S _ _ T Θ v w167635
    obtain ⟨w223361, v', w575759, hv'⟩ := w141809 S T Θ v w167635
    have h := w728137 _ _ w223361 v' w575759
    rw [w273736 v hv', w273736 v hv', ← map_mul, w688478, w985526] at h
    have hcoeff := v621234.w047766.w485408 h w513829
    rw [w964274, coeff_map, coeff_mul, map_sum] at hcoeff
    rw [hcoeff]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, RingHom.coe_coe, w293538, w293538]
    rfl

end w403962.w820376.w057328
