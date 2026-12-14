module
public import P.M90375
public import P.M30312

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial w357961 w357961.w560388.w846893 w121505

variable {𝒞 : Cone} {d₀ d' : ℕ}

section w218936

private theorem w346510 {σ τ R K : Type*} [CommRing R] [CommRing K]
    (φ : R →+* MvPolynomial σ K) (hφ : ∀ r, (φ r).totalDegree = 0) (g : τ → MvPolynomial σ K)
    (F : MvPolynomial τ R) (B : ℕ)
    (hB : ∀ m ∈ F.support, (m.sum fun j k => k * (g j).totalDegree) ≤ B) :
    (eval₂Hom φ g F).totalDegree ≤ B := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine totalDegree_finsetSum_le fun m hm => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [hφ, zero_add]
  refine (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun j _ => totalDegree_pow _ _).trans ?_)
  exact hB m hm

private theorem w466201 {σ K : Type*} [CommRing K] (n : ℤ) :
    (Int.castRingHom (MvPolynomial σ K) n).totalDegree = 0 := by
  rw [eq_intCast, ← map_intCast (C : K →+* MvPolynomial σ K)]
  exact totalDegree_C _

private theorem w396382 {σ K : Type*} [CommRing K]
    (q : Polynomial (MvPolynomial σ K)) (x : MvPolynomial σ K) (A D B : ℕ)
    (hA : ∀ n, (q.coeff n).totalDegree ≤ A) (hD : q.natDegree ≤ D) (hx : x.totalDegree ≤ B) :
    (q.eval x).totalDegree ≤ A + D * B := by
  rw [Polynomial.eval_eq_sum_range]
  refine totalDegree_finsetSum_le fun i hi => ?_
  refine (totalDegree_mul _ _).trans (add_le_add (hA i) ((totalDegree_pow _ _).trans ?_))
  have : i ≤ D := by have := Finset.mem_range.1 hi; omega
  exact Nat.mul_le_mul this hx

private theorem w683183 {σ K : Type*} [CommRing K] {d : ℕ}
    (f : Fin d → MvPolynomial σ K) (A : ℕ) (hf : ∀ k, (f k).totalDegree ≤ A) (n : ℕ) :
    ((∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff n).totalDegree ≤ A := by
  rw [Polynomial.finsetSum_coeff]
  refine totalDegree_finsetSum_le fun k _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs
  · exact hf k
  · simp

private theorem w116417 {R : Type*} [CommRing R] {d : ℕ} (f : Fin d → R) :
    (∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).natDegree ≤ d :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans k.2.le

private theorem w121706 {σ K : Type*} [CommRing K] {d : ℕ}
    (f : Fin d → MvPolynomial σ K) (A : ℕ) (hf : ∀ k, (f k).totalDegree ≤ A) (n : ℕ) :
    ((Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff
      n).totalDegree ≤ A := by
  rw [Polynomial.coeff_add]
  refine (totalDegree_add _ _).trans (max_le ?_ (w683183 f A hf n))
  rw [Polynomial.coeff_X_pow]
  split_ifs <;> simp

private theorem w279866 {R : Type*} [CommRing R] {d : ℕ} (f : Fin d → R) :
    (Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).natDegree ≤ d :=
  (Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le d)
    (w116417 f))

private theorem w454880 {σ K : Type*} [CommRing K]
    (q : Polynomial (MvPolynomial σ K)) (A : ℕ) (hq : ∀ n, (q.coeff n).totalDegree ≤ A) (n : ℕ) :
    ((Polynomial.derivative q).coeff n).totalDegree ≤ A := by
  rw [Polynomial.coeff_derivative]
  refine (totalDegree_mul _ _).trans ?_
  have h0 : ((n : MvPolynomial σ K) + 1).totalDegree = 0 := by
    rw [← Nat.cast_succ, ← map_natCast (C : K →+* MvPolynomial σ K)]
    exact totalDegree_C _
  rw [h0, add_zero]
  exact hq _

variable (K : Type) [CommRing K] [Nontrivial K]

private theorem w370640 (t : w121505 𝒞 d₀ d') :
    (w885687 K t : w815303 𝒞 d₀ d' K).totalDegree ≤ 2 := by
  refine (totalDegree_mul _ _).trans ?_
  simp [w158719, w670252, totalDegree_X]

private theorem w782299 (c : Bool) (t : w121505 𝒞 d₀ d') :
    (if w761997 c t then w885687 K t else (0 : w815303 𝒞 d₀ d' K)).totalDegree ≤ 2 := by
  split_ifs
  · exact w370640 K t
  · simp

private theorem w808823 (c : Bool) (q : w433030 𝒞 d₀ d') :
    (w009719 K c q).totalDegree ≤ 2 * q.totalDegree := by
  refine w346510 _ (fun r => w466201 r) _ _ _ fun m hm => ?_
  calc (m.sum fun j k => k * (if w761997 c j then w885687 K j else 0).totalDegree)
      ≤ m.sum fun _ k => k * 2 :=
        Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (w782299 K c j)
    _ = 2 * m.sum fun _ k => k := by
        simp only [Finsupp.sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 2 * q.totalDegree := Nat.mul_le_mul_left _ (le_totalDegree hm)

private theorem w708641 (c : Bool) (q : Polynomial (w433030 𝒞 d₀ d'))
    (x : w815303 𝒞 d₀ d' K) (D B : ℕ) (hq : ∀ n, (q.coeff n).totalDegree ≤ 1)
    (hD : q.natDegree ≤ D) (hx : x.totalDegree ≤ B) :
    ((q.map (w009719 K c)).eval x).totalDegree ≤ 2 + D * B := by
  refine w396382 _ _ 2 D B (fun n => ?_) ((Polynomial.natDegree_map_le).trans hD) hx
  rw [Polynomial.coeff_map]
  exact (w808823 K c _).trans (by have := hq n; omega)

private theorem w208885 (t : w121505 𝒞 d₀ d') :
    (X t : w433030 𝒞 d₀ d').totalDegree ≤ 1 := by
  rw [totalDegree_X]

private theorem w487201 : (w880971 K : w815303 𝒞 d₀ d' K).totalDegree ≤ 1 := by
  simp [w880971, totalDegree_X]

private theorem w147016 (c : Bool) :
    (w699091 K c : w815303 𝒞 d₀ d' K).totalDegree ≤ d' + 2 := by
  have := w708641 K c (w114471 (𝒞 := 𝒞) (d₀ := d₀) c) (w880971 K) d' 1
    (w683183 _ 1 fun k => w208885 _) (w116417 _)
    (w487201 K)
  unfold w699091
  omega

private theorem w260567 (c : Bool) (q : Polynomial (w433030 𝒞 d₀ d'))
    (hq : ∀ n, (q.coeff n).totalDegree ≤ 1) (hD : q.natDegree ≤ d₀) :
    ((q.map (w009719 K c)).eval (w699091 K c)).totalDegree ≤ 2 + d₀ * (d' + 2) :=
  w708641 K c q _ d₀ (d' + 2) hq hD (w147016 K c)

private theorem w508819 (c : Bool) (n : ℕ) :
    ((w335294 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).coeff n).totalDegree ≤ 1 :=
  w121706 _ 1 (fun _ => w208885 _) n

private theorem w972871 (c : Bool) :
    (w335294 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).natDegree ≤ d₀ := w279866 _

private theorem w683949 (c : Bool) :
    (w609203 K c : w815303 𝒞 d₀ d' K).totalDegree ≤ 2 + d₀ * (d' + 2) := by
  have h1 := w972871 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have h2 := Polynomial.natDegree_derivative_le (w335294 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c)
  exact w260567 K c _ (w454880 _ 1 (w508819 c))
    (by omega)

private theorem w118117 (c : Bool) (a : 𝒞.θ) :
    (w328979 K c a : w815303 𝒞 d₀ d' K).totalDegree ≤ 2 + d₀ * (d' + 2) :=
  w260567 K c _ (w683183 _ 1 fun _ => w208885 _)
    (w116417 _)

private theorem w364376 (c : Bool) (a : 𝒞.θ) :
    (((Polynomial.derivative (w196977 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a)).map
      (w009719 K c)).eval (w699091 K c)).totalDegree ≤ 2 + d₀ * (d' + 2) :=
  w260567 K c _ (w454880 _ 1
      (w683183 _ 1 fun _ => w208885 _))
    (by
      have h1 : (w196977 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).natDegree ≤ d₀ :=
        w116417 _
      have h2 := Polynomial.natDegree_derivative_le (w196977 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a)
      omega)

private theorem w275209 (c : Bool) (j : 𝒞.η) :
    (w163114 K c j : w815303 𝒞 d₀ d' K).totalDegree ≤ d' + 2 := by
  have := w708641 K c (w591450 (𝒞 := 𝒞) (d₀ := d₀) fun k => X (w744859 c j k))
    (w880971 K) d' 1 (w683183 _ 1 fun k => w208885 _)
    (w116417 _) (w487201 K)
  unfold w163114
  omega

private theorem w968403 (c : Bool) (f : 𝒞.Φ) :
    (w855846 K c f : w815303 𝒞 d₀ d' K).totalDegree ≤ d' + 2 := by
  have := w708641 K c (w252135 (𝒞 := 𝒞) (d₀ := d₀) c f)
    (w880971 K) d' 1 (w683183 _ 1 fun k => w208885 _)
    (w116417 _) (w487201 K)
  unfold w855846
  omega

private theorem w393504 (p : ℕ) (c : Bool) (t : w121505 𝒞 d₀ d') :
    (w985534 K p c t : w815303 𝒞 d₀ d' K).totalDegree ≤ 4 * p + 1 := by
  unfold w985534
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    have h1 := totalDegree_pow (w670252 K : w815303 𝒞 d₀ d' K) p
    simp only [w158719, w670252, totalDegree_X] at h1 ⊢
    omega
  · refine (totalDegree_mul _ _).trans ?_
    refine (add_le_add ((totalDegree_mul _ _).trans (add_le_add (totalDegree_pow _ _) le_rfl))
      (totalDegree_pow _ _)).trans ?_
    simp only [w158719, w670252, totalDegree_X]
    omega

private theorem w985277 (p : ℕ) [Fact p.Prime]
    (z : Fin (d₀ + 1) → w815303 𝒞 d₀ d' K) (o : Fin (d₀ + 1) → w815303 𝒞 d₀ d' K)
    (hz : ∀ k : Fin (d₀ + 1), (k : ℕ) < d₀ → (z k).totalDegree ≤ 2)
    (hz' : ∀ k : Fin (d₀ + 1), ¬ (k : ℕ) < d₀ → (z k).totalDegree = 0)
    (ho : ∀ k, (o k).totalDegree ≤ 4 * p + 1) (c : Bool) :
    (eval₂Hom (Int.castRingHom _) (Sum.elim (Sum.elim z o) fun _ => w699091 K c)
      (w112529 p d₀)).totalDegree ≤ (d' + 2) * (p * d₀) + (4 * p + 1) := by
  obtain ⟨hhom, w313712, -⟩ := Classical.choose_spec (w409066 d₀ p)
  refine w346510 _ (fun r => w466201 r) _ _ _ fun m hm => ?_
  have hw := hhom (mem_support_iff.1 hm)
  have h1 := w313712 m hm
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hw
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, smul_eq_mul] at hw ⊢
  have w512847 := w147016 K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have e1 : ∀ k : Fin (d₀ + 1), m (Sum.inl (Sum.inl k)) * (z k).totalDegree ≤
      (d' + 2) * (m (Sum.inl (Sum.inl k)) * (d₀ - (k : ℕ))) := by
    intro k
    by_cases hk : (k : ℕ) < d₀
    · have := hz k hk
      have h2 : 1 ≤ d₀ - (k : ℕ) := by omega
      calc m (Sum.inl (Sum.inl k)) * (z k).totalDegree ≤ m (Sum.inl (Sum.inl k)) * (d' + 2) :=
            Nat.mul_le_mul_left _ (by omega)
        _ ≤ m (Sum.inl (Sum.inl k)) * ((d' + 2) * (d₀ - (k : ℕ))) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ h2)
        _ = _ := by ring
    · rw [hz' k hk]; simp
  have e2 : ∀ k : Fin (d₀ + 1), m (Sum.inl (Sum.inr k)) * (o k).totalDegree ≤
      (4 * p + 1) * m (Sum.inl (Sum.inr k)) := fun k => by
    rw [mul_comm]; exact Nat.mul_le_mul_right _ (ho k)
  have w694113 : m (Sum.inr ()) * (w699091 K c : w815303 𝒞 d₀ d' K).totalDegree ≤
      (d' + 2) * m (Sum.inr ()) := by rw [mul_comm]; exact Nat.mul_le_mul_right _ w512847
  have s1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => e1 k
  have s2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => e2 k
  rw [← Finset.mul_sum] at s1 s2
  have hw' : ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inl k)) * (d₀ - (k : ℕ)) + m (Sum.inr ()) ≤
      p * d₀ := by
    have : ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inl k)) * (d₀ - (k : ℕ)) +
        ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inr k)) * (p * (d₀ - (k : ℕ))) + m (Sum.inr ()) * 1 =
          p * d₀ := by exact_mod_cast hw
    have := Nat.zero_le (∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inr k)) * (p * (d₀ - (k : ℕ))))
    omega
  have s2' : (4 * p + 1) * ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inr k)) ≤ 4 * p + 1 :=
    (Nat.mul_le_mul_left _ h1).trans (by simp)
  calc _ ≤ (d' + 2) * ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inl k)) * (d₀ - (k : ℕ)) +
        (4 * p + 1) * ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inr k)) + (d' + 2) * m (Sum.inr ()) :=
        add_le_add (add_le_add s1 s2) w694113
    _ ≤ _ := by nlinarith

end w218936

section w760695

variable (K : Type) [CommRing K] [Nontrivial K]

private theorem w378453 (p : ℕ) [Fact p.Prime] (c : Bool) :
    (w989678 K p c : w815303 𝒞 d₀ d' K).totalDegree ≤ (d' + 2) * (p * d₀) + (4 * p + 1) := by
  refine w985277 K p _ _ (fun k hk => ?_) (fun k hk => ?_) (fun k => ?_) c
  · simp only [w178329, dite_eq_left hk]; exact w370640 K _
  · simp only [w178329, dite_eq_right hk, totalDegree_one]
  · unfold w738189
    split_ifs
    · exact w393504 K p c _
    · simp

private theorem w349937 (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) :
    (w570452 K p c a : w815303 𝒞 d₀ d' K).totalDegree ≤ (d' + 2) * (p * d₀) + (4 * p + 1) := by
  refine w985277 K p _ _ (fun k hk => ?_) (fun k hk => ?_) (fun k => ?_) c
  · simp only [w092093, dite_eq_left hk]; exact w370640 K _
  · simp only [w092093, dite_eq_right hk, totalDegree_zero]
  · unfold w599147
    split_ifs
    · exact w393504 K p c _
    · simp

private theorem w342435 (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) :
    (w752343 K p c a : w815303 𝒞 d₀ d' K).totalDegree ≤
      p * ((2 + d₀ * (d' + 2)) + (d' + 2) * d₀ + 5) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have h1 := w364376 K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a
  have h2 := w683949 K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have h3 := w378453 K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') p c
  have h4 := w349937 K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') p c a
  unfold w752343
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_neg]
    have := (totalDegree_pow
      (((Polynomial.derivative (w196977 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a)).map
        (w009719 K c)).eval (w699091 K c)) p)
    have := Nat.mul_le_mul_left p h1
    nlinarith
  · refine (totalDegree_mul _ _).trans ?_
    have := totalDegree_pow (w609203 K c : w815303 𝒞 d₀ d' K) p
    have := Nat.mul_le_mul_left p h2
    nlinarith

omit [Nontrivial K] in
private theorem w529482 {ι : Type} {dep : ι → ℕ} (g : ℕ) (P : v129527 K dep)
    (G : v973332 dep ⊕ Unit → w815303 𝒞 d₀ d' K) (Y M W : ℕ)
    (hG : ∀ v, (G (Sum.inl v)).totalDegree ≤ Y + v.1.2 * M)
    (hW : (G (Sum.inr ())).totalDegree ≤ W) :
    (aeval G (w830013 K g P)).totalDegree ≤
      Y * P.totalDegree + M * weightedTotalDegree (fun v : v973332 dep => v.1.2) P + g * W := by
  unfold w830013
  rw [map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [show algebraMap K (w815303 𝒞 d₀ d' K) (P.coeff m) = C (P.coeff m) from rfl, totalDegree_C,
    zero_add]
  refine (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun j _ => totalDegree_pow _ _).trans ?_)
  change (Finsupp.sum (m.mapDomain Sum.inl + Finsupp.single (Sum.inr ()) (g - w387427 m))
    fun j k => k * (G j).totalDegree) ≤ _
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_single_index (zero_mul _)]
  have hsum : (m.sum fun v k => k * (G (Sum.inl v)).totalDegree) ≤
      Y * (m.sum fun _ k => k) + M * (m.sum fun v k => k * v.1.2) := by
    simp only [Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have := hG v
    nlinarith
  have w795580 : (m.sum fun _ k => k) ≤ P.totalDegree := le_totalDegree hm
  have hw : (m.sum fun v k => k * v.1.2) ≤ weightedTotalDegree (fun v : v973332 dep => v.1.2) P := by
    have := le_weightedTotalDegree (fun v : v973332 dep => v.1.2) hm
    rw [Finsupp.weight_apply] at this
    simpa [smul_eq_mul] using this
  have he : (g - w387427 m) * (G (Sum.inr ())).totalDegree ≤ g * W :=
    Nat.mul_le_mul (Nat.sub_le _ _) hW
  have := Nat.mul_le_mul_left Y w795580
  have := Nat.mul_le_mul_left M hw
  omega

end w760695

def w921811 (d₀ d' g e a : ℕ) : ℕ :=
  a * ((d' + 2) + ((2 + d₀ * (d' + 2)) + (d' + 2)) * (e + 1) +
    ((2 + d₀ * (d' + 2)) + (d' + 2) * d₀ + 5) * g + g * (2 + d₀ * (d' + 2))) +
    (2 + d₀ * (d' + 2))

theorem w439123 {d₀ d' g e a D₀ D' G E A : ℕ} (h₀ : d₀ ≤ D₀) (h' : d' ≤ D')
    (hg : g ≤ G) (he : e ≤ E) (ha : a ≤ A) :
    w921811 d₀ d' g e a ≤ w921811 D₀ D' G E A := by
  unfold w921811
  gcongr

theorem w795822 (𝒞 : Cone) (d₀ d' g e b a : ℕ) (p : ℕ) [Fact p.Prime]
    (a₀ : 𝒞.θ) (c : Bool) (P : 𝒞.Φ → v129527 (w080701.w702044 p) 𝒞.depth)
    (hP : 𝒞.w103428 p g e b P) (u : Bool) :
    degreeOf (Sum.inr u)
      (w328949 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (w080701.w702044 p) p g a b a₀ c P) ≤
      p * w921811 d₀ d' g e a := by
  unfold w921811
  refine (degreeOf_le_totalDegree _ _).trans ?_
  set K := w080701.w702044 p
  set Z := d' + 2
  set Y := 2 + d₀ * (d' + 2)
  set L := (2 + d₀ * (d' + 2)) + (d' + 2) * d₀ + 5 with hL
  have hG : ∀ v, (w523346 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c (Sum.inl v)).totalDegree ≤
      (Y + Z) + v.1.2 * (p * L) := by
    rintro ⟨⟨w, l⟩, hl⟩
    rcases w with a' | j
    · change (if l = 0 then w328979 K c a' else w752343 K p c a').totalDegree ≤ _
      split_ifs with h0
      · exact (w118117 K c a').trans (by omega)
      · have w239942 : l = 1 := by simp [Cone.depth] at hl; omega
        subst w239942
        exact (w342435              K p c a').trans (by simp [hL])
    · change (w163114 K c j).totalDegree ≤ _
      exact (w275209 K c j).trans (by omega)
  have hW : (w523346 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c (Sum.inr ())).totalDegree ≤ p * Y := by
    simp only [w523346, Sum.elim_inr]
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (w683949 K c))
  have hf : ∀ f, (w855846 K c f ^ p * aeval (w523346 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c)
      (w830013 K g (P f))).totalDegree ≤
      p * (Z + (Y + Z) * (e + 1) + L * g + g * Y) := by
    intro f
    obtain ⟨-, htd, w721472⟩ := hP.1 f
    refine (totalDegree_mul _ _).trans ?_
    have h1 : (w855846 K c f ^ p : w815303 𝒞 d₀ d' K).totalDegree ≤ p * Z :=
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (w968403 K c f))
    have h2 := w529482 K g (P f) _ (Y + Z) (p * L) (p * Y) hG hW
    have h3 := Nat.mul_le_mul_left (Y + Z) htd
    have h4 := Nat.mul_le_mul_left (p * L) w721472
    calc _ ≤ p * Z + ((Y + Z) * (p * (e + 1)) + p * L * g + g * (p * Y)) := by omega
      _ = p * (Z + (Y + Z) * (e + 1) + L * g + g * Y) := by ring
  unfold w328949
  refine (totalDegree_mul _ _).trans ?_
  have hs := totalDegree_finsetSum_le (s := Finset.univ) fun f _ => hf f
  have w462571 := (totalDegree_pow (∑ f, w855846 K c f ^ p * aeval (w523346 (𝒞 := 𝒞) (d₀ := d₀)
    (d' := d') K p c) (w830013 K g (P f))) a).trans (Nat.mul_le_mul_left a hs)
  have w800715 : (w328979 K c a₀ ^ (p - a * b) : w815303 𝒞 d₀ d' K).totalDegree ≤ p * Y :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.sub_le _ _) (w118117 K c a₀))
  calc _ ≤ a * (p * (Z + (Y + Z) * (e + 1) + L * g + g * Y)) + p * Y := add_le_add w462571 w800715
    _ = _ := by ring

end w439130.w611278

