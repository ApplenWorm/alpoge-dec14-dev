module
public import P.M04412
public import P.M06900

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v477383
open w357961 w357961.w560388.w846893 MvPolynomial w439130.V.v756704 w439130.V.v621234
  w439130.V.w618655.v477383.w764528
open w439130.w966260.Core (v827334 w647678)

private theorem w424165 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem w316717 {G G' : ℕ → ℕ} (h : Lift G G') {g n t N : ℕ} (hN : N ≤ G g) :
    n * N * t ≤ G' (g + n + t) := by
  set b := g + n + t
  have hG := h.1
  have hb : n * t ≤ G b := by
    have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : n * t ≤ (b + 2) ^ 2 := by
      have : n ≤ b + 2 := by omega
      have : t ≤ b + 2 := by omega
      nlinarith
    exact h3.trans (h2.trans (hG.2 b))
  have w285842 : N ≤ G b := hN.trans (hG.1 (by omega))
  have hsq : G b * G b ≤ G^[2] b := by
    have h2 : (G b + 2) ^ 2 ≤ (G b + 2) ^ (G b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have : G b * G b ≤ (G b + 2) ^ 2 := by nlinarith
    simpa using this.trans (h2.trans (hG.2 (G b)))
  have w571671 : G^[2] b ≤ G^[99] b :=
    Function.monotone_iterate_of_id_le (fun x => w424165 hG x) (by norm_num : 2 ≤ 99) b
  calc n * N * t = N * (n * t) := by ring
    _ ≤ G b * G b := Nat.mul_le_mul w285842 hb
    _ ≤ G' b := hsq.trans (w571671.trans (h.2 b))

theorem w786950 : w744619 := by
  intro clear G G' hGG' w518335 γ Φ B _ _ _ s 𝓜 I g w536946 hcomp w700477 n t hn
  obtain ⟨N, w729139, hN⟩ := w518335 γ Φ B s 𝓜 I g w536946 hcomp w700477
  refine ⟨n * N * t, w316717 hGG' w729139, fun p _ c hc κ l E k Q R hR hF J w513829 => ?_⟩
  obtain ⟨ρ, hρ, w799057⟩ := hN p (w080701.w702044 p) n (t + 1) c hn hc
  have hG := w790387 𝓜 (κ := κ) hn (N : ℝ) ρ (fun f j hj J => (hρ f j hj).2 J) l E k R hR
  have hH : ∀ a, ((w452634 p 𝓜 κ n l E ρ R).coeff J).coeff a ∈
        w271546 p _ (w080701.w702044 p) 1 ((N * t : ℕ) : ℝ) ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < w724118 p a →
        ((w452634 p 𝓜 κ n l E ρ R).coeff J).coeff a = 0) :=
    fun a => ⟨w606670.2 fun b hb => ((w606670.1 (hG J a).1) b hb).trans (by
      push_cast
      exact mul_le_mul_of_nonneg_left w513829 (Nat.cast_nonneg N)), (hG J a).2⟩
  obtain ⟨R', w480605, w619919⟩ := w719900 (𝓜 := 𝓜) (κ := κ) clear hn (N * t) k _ hH
  refine ⟨R', by rwa [← Nat.mul_assoc] at w480605, ?_⟩
  intro S _ _ T Θ v u c' h1 h2 h3
  have hc' : ∀ g, w584929 p S s n t (c' g) =
      WittVector.map (algebraMap (w080701.w702044 p) (w343906 p S s n t)) (c g) := fun g => by
    ext j
    simp only [w584929, c', WittVector.map_coeff]
    exact (IsScalarTower.algebraMap_apply (w080701.w702044 p) S (w343906 p S s n t) _).symm
  have w167635 := w895456 𝓜 (w584929 p S s n t) (c := c') ⟨h1, h2, h3⟩
  simp only [hc'] at w167635
  have w379503 : ∀ J' : v174850 fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ v957260 p 1 J' →
      ev (w080701.w702044 p) _ (w511317 p S s n t) (monomial J' 1) = 0 := fun J' hJ' => by
    rw [w970789, map_monomial, map_one]
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
  obtain ⟨w223361, v', w575759, hv'⟩ := w799057 (w343906 p S s n t) (fun i => w584929 p S s n t (T i))
    (w511317 p S s n t) (w584929 p S s n t Θ) (fun f => w584929 p S s n t (v f)) w167635 w379503
  have w365541 := hF (w343906 p S s n t)
    ((fun i => w584929 p S s n t (T i)) + w511317 p S s n t) w223361 v'
    (fun b => Units.map (w584929 p S s n t) (u b)) w575759.1 w575759.2.1 w575759.2.2
  have hv'' : ∀ f, w647678 n (v' f) (((fun f => w584929 p S s n t (v f)) *
      w834502 ρ (fun f => w584929 p S s n t (v f)) (w511317 p S s n t)) f) := hv'
  have hg0 : (κ.w464261 𝓜 l E v' (fun b => Units.map (w584929 p S s n t) (u b))).coeff 0 =
      algebraMap S _ ((κ.w464261 𝓜 l E v u).coeff 0) *
        (κ.w464261 𝓜 l E (w834502 ρ (fun f => w584929 p S s n t (v f))
          (w511317 p S s n t)) 1).coeff 0 := by
    have e : (κ.w464261 𝓜 l E v' (fun b => Units.map (w584929 p S s n t) (u b))).coeff 0 =
        (κ.w464261 𝓜 l E ((fun f => w584929 p S s n t (v f)) *
          w834502 ρ (fun f => w584929 p S s n t (v f)) (w511317 p S s n t))
          (fun b => Units.map (w584929 p S s n t) (u b))).coeff 0 := by
      rw [w976310, w976310, hv'' _ 0 hn, hv'' _ 0 hn]
    rw [e, w987923, w133941, WittVector.mul_coeff_zero, w584929, WittVector.map_coeff]
  have w102971 : ev (w080701.w702044 p) _
      (κ.w719260 𝓜 v' (fun b => Units.map (w584929 p S s n t) (u b))) R =
      ev (w080701.w702044 p) _ (fun i => w584929 p S s n t (κ.w719260 𝓜 v u i) *
        κ.w719260 𝓜 (w834502 ρ (fun f => w584929 p S s n t (v f))
          (w511317 p S s n t)) 1 i) R := by
    have h := w480998 (K := w080701.w702044 p) (dep := fun _ : v298554 Φ s => n)
      (fun i => w735360 𝓜 κ n (fun b => Units.map (w584929 p S s n t) (u b))
        (fun g => w711854.w763967.2 (hv'' g)) i)
    rw [h, w003590, show κ.w719260 𝓜 (fun f => w584929 p S s n t (v f))
        (fun b => Units.map (w584929 p S s n t) (u b)) =
        fun i => w584929 p S s n t (κ.w719260 𝓜 v u i) from funext (w107984 𝓜 κ _ v u)]
    rfl
  have w903009 : w445778 𝓜 t κ v u (w452634 p 𝓜 κ n l E ρ R) =
      (κ.w464261 𝓜 l E (w834502 ρ (fun f => w584929 p S s n t (v f))
          (w511317 p S s n t)) 1).coeff 0 ^ p ^ (n - 1) *
        ev (w080701.w702044 p) _ (fun i => w584929 p S s n t (κ.w719260 𝓜 v u i) *
          κ.w719260 𝓜 (w834502 ρ (fun f => w584929 p S s n t (v f))
            (w511317 p S s n t)) 1 i) R := by
    have hw : (fun f => WittVector.map
        (w445778 (K := w080701.w702044 p) (n := n) 𝓜 t κ v u).toRingHom (w551851 p n ρ f)) =
        w834502 ρ (fun f => w584929 p S s n t (v f)) (w511317 p S s n t) :=
      funext fun f => w301384 𝓜 κ v u ρ f
    have w794512 : (fun b => Units.map
        (WittVector.map (p := p) (w445778 (K := w080701.w702044 p) (n := n) 𝓜 t κ v u).toRingHom :
          WittVector p (v129527 (v129527 (v129527 (w080701.w702044 p) fun _ : Φ => n) fun _ : v298554 Φ s => n)
            fun _ : Fin s => n) →* WittVector p (w343906 p S s n t))
        ((1 : Bool → (WittVector p (v129527 (v129527 (v129527 (w080701.w702044 p) fun _ : Φ => n)
          fun _ : v298554 Φ s => n) fun _ : Fin s => n))ˣ) b)) = 1 := funext fun b => by simp
    have e1 : w445778 𝓜 t κ v u ((κ.w464261 𝓜 l E (w551851 p n ρ) 1).coeff 0) =
        (WittVector.map (w445778 (K := w080701.w702044 p) (n := n) 𝓜 t κ v u).toRingHom
          (κ.w464261 𝓜 l E (w551851 p n ρ) 1)).coeff 0 :=
      (WittVector.map_coeff _ _ _).symm
    rw [w452634, map_mul, map_pow, e1, ← w133941, hw, w794512, w968919]
    congr 1
    refine DFunLike.congr_fun
      (w480998 (K := w080701.w702044 p) (dep := fun _ : v298554 Φ s => n) fun i => ?_) R
    simp only [w300491.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
    rw [w330741, ← w107984 𝓜 κ
      (WittVector.map (w445778 (K := w080701.w702044 p) (n := n) 𝓜 t κ v u).toRingHom)
      (w551851 p n ρ) 1, hw, w794512]
  have hL : ev (w080701.w702044 p) _ ((fun i => w584929 p S s n t (T i)) + w511317 p S s n t) Q =
      Ideal.Quotient.mk _ (ev (w080701.w702044 p) _ (w300491.map C T + w317477 p _ S) Q) := by
    have e : (fun i => w584929 p S s n t (T i)) + w511317 p S s n t =
        w300491.map (Ideal.Quotient.mkₐ (w080701.w702044 p) (w363190 p S s n t) :
          (v129527 S fun _ : Fin s => n) →+* w343906 p S s n t) (w300491.map C T + w317477 p _ S) := by
      rw [w300491.v984210]
      congr 1
    rw [e, ← w968919, Ideal.Quotient.mkₐ_eq_mk]
  have w065034 : (ev (w080701.w702044 p) _ (w300491.map C T + w317477 p _ S) Q).coeff J =
      ev (w080701.w702044 p) _ T (D p _ J Q) := by
    classical
    rw [v393700 (w300491.map C T) (w317477 p _ S) Q (s := insert J (w073250 p _ (w080701.w702044 p) Q).support)
      (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
    · rw [w717205, map_monomial, map_one, w850502, coeff_C_mul, coeff_monomial, ite_eq_left rfl,
        mul_one]
    · intro I _ hI
      rw [w717205, map_monomial, map_one, w850502, coeff_C_mul, coeff_monomial, ite_eq_right hI,
        mul_zero]
    · intro h
      exact absurd (Finset.mem_insert_self _ _) h
  have w062960 : Ideal.Quotient.mk (w363190 p S s n t)
      (ev (w080701.w702044 p) _ (w300491.map C T + w317477 p _ S) Q) =
      Ideal.Quotient.mk _ (C ((κ.w464261 𝓜 l E v u).coeff 0 ^ p ^ (n - 1)) *
        MvPolynomial.map (w322544 𝓜 n κ v u).toRingHom (w452634 p 𝓜 κ n l E ρ R)) := by
    rw [← hL, w365541, hg0, w102971, map_mul, v642294, map_pow, mul_pow, mul_assoc]
    congr 1
    rw [← w903009]
    rfl
  have hcoeff : ev (w080701.w702044 p) _ T (D p _ J Q) = (κ.w464261 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) *
      aevalTower (ev (w080701.w702044 p) _ v) (fun x => (κ.w719260 𝓜 v u x.1.1).coeff x.1.2)
        ((w452634 p 𝓜 κ n l E ρ R).coeff J) := by
    have := w485408 w062960 w513829
    rw [w065034, coeff_C_mul, coeff_map] at this
    exact this
  have hh := (w536946 (WittVector p S) c' T Θ v (w843271 _ hc) h1 h2 h3).2.1 κ.top
  have hinv : (v κ.top).coeff 0 * (v (𝓜.inv κ.top)).coeff 0 = 1 := by
    rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
  have w462571 : (v κ.top ^ (n * N * t)).coeff 0 = (v κ.top).coeff 0 ^ (n * N * t) := by
    simp only [← WittVector.constantCoeff_apply, map_pow]
  have hab : ((v κ.top).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
      ((v (𝓜.inv κ.top)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
    rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow, hinv,
      one_pow]
  rw [hcoeff, w619919 S v u, w052488, WittVector.mul_coeff_zero, w462571]
  linear_combination (-((κ.w464261 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) *
    aevalTower (ev (w080701.w702044 p) _ v) (fun x => (κ.w719260 𝓜 v u x.1.1).coeff x.1.2)
      ((w452634 p 𝓜 κ n l E ρ R).coeff J))) * hab

end w439130.V.w618655.v477383
