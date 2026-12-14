import P.M14448
import P.M72380

namespace w439130.w893729.w052580
open MvPolynomial
namespace w614923

variable {A : Type} [CommRing A]

theorem split (p : MvPolynomial (Fin 2) A) : ∃ h k, p = C (constantCoeff p) + X 0 * h + X 1 * k := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨h, k, e⟩ := hp
    obtain ⟨h', k', e'⟩ := hq
    exact ⟨h + h', k + k', by rw [map_add, map_add]; linear_combination e + e'⟩
  | mul_X p i _ =>
    fin_cases i
    · exact ⟨p, 0, by simp [mul_comm]⟩
    · exact ⟨0, p, by simp [mul_comm]⟩

noncomputable abbrev w037897 (b : A) (j : Fin 2) : w907624 b := Ideal.Quotient.mk _ (X j)

theorem w624537 (b : A) : w037897 b 0 * w037897 b 1 = algebraMap A _ b := by
  rw [← map_mul]
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)

theorem w597897 [IsDomain A] {b : A} (hb : b ≠ 0) (s t : w907624 b) (h : w037897 b 1 * s + w037897 b 0 * t = 0) :
    ∃ c, s = c * w037897 b 0 ∧ t = -c * w037897 b 1 := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
  rw [← map_mul, ← map_mul, ← map_add, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h
  obtain ⟨p, hp⟩ := h
  have h0 : constantCoeff p = 0 := by simpa [hb] using congr(constantCoeff $hp)
  obtain ⟨h, k, e⟩ := split p
  rw [h0, map_zero, zero_add] at e
  subst e
  have h1 : X 0 ∣ X 1 * (s + C b * k) :=
    ⟨-t - C b * h + X 1 * (X 0 * h + X 1 * k), by linear_combination -hp⟩
  obtain ⟨c, hc⟩ := (X_dvd_mul_iff.mp h1).resolve_left (by rw [X_dvd_X]; decide)
  have h2 : t + C b * h = X 1 * (X 0 * h + X 1 * k - c) :=
    mul_left_cancel₀ (X_ne_zero 0) (by linear_combination -hp - X 1 * hc)
  refine ⟨Ideal.Quotient.mk _ (c - X 1 * k), ?_, ?_⟩
  · rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton']
    exact ⟨k, by linear_combination -hc⟩
  · rw [← map_neg, ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton']
    exact ⟨h, by linear_combination -h2⟩

theorem w143003 [IsDomain A] {b : A} (hb : b ≠ 0) {T : Type} [CommRing T] [Algebra (w907624 b) T]
    [Module.Flat (w907624 b) T] (s t : T) (h : w037897 b 1 • s + w037897 b 0 • t = 0) :
    ∃ c, s = w037897 b 0 • c ∧ t = -(w037897 b 1 • c) := by
  obtain ⟨k, a, y, h1, h2⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := w907624 b) (M := T)
    (f := ![w037897 b 1, w037897 b 0]) (x := ![s, t]) (by simpa using h)
  choose c hc hc' using fun j => w597897 hb (a 0 j) (a 1 j) (by simpa using h2 j)
  refine ⟨∑ j, c j • y j, (h1 0).trans ?_, (h1 1).trans ?_⟩
  · simp only [Finset.smul_sum, hc, smul_smul, mul_comm]
  · simp only [Finset.smul_sum, hc', smul_smul, ← Finset.sum_neg_distrib, neg_mul, neg_smul, mul_comm (c _)]

theorem w651890 {b : A} {T : Type} [CommRing T] [Algebra (w907624 b) T] [Algebra A T] [IsScalarTower A (w907624 b) T]
    (D : Derivation A T T) (I : Ideal T) (h : ∀ j, D (algebraMap _ T (w037897 b j)) ∈ I) (s : w907624 b) :
    D (algebraMap _ T s) ∈ I := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  induction s using MvPolynomial.induction_on with
  | C a =>
    have : algebraMap (w907624 b) T (Ideal.Quotient.mk _ (C a)) = algebraMap A T a :=
      (IsScalarTower.algebraMap_apply A (w907624 b) T a).symm
    rw [this, D.map_algebraMap]; exact I.zero_mem
  | add p q hp hq => rw [map_add, map_add, D.map_add]; exact I.add_mem hp hq
  | mul_X p i hp => rw [map_mul, map_mul, D.leibniz]; exact I.add_mem (I.smul_mem _ (h i)) (I.smul_mem _ hp)

theorem v466447 {b : A} {k : Type} [CommRing k] [Algebra (w907624 b) k] [Algebra A k] [IsScalarTower A (w907624 b) k]
    (h : ∀ j, algebraMap _ k (w037897 b j) = 0) : ∃ D : Derivation A (w907624 b) k, D (w037897 b 0) = 1 := by
  let : Algebra (MvPolynomial (Fin 2) A) k := ((algebraMap (w907624 b) k).comp (Ideal.Quotient.mk _)).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin 2) A) (w907624 b) k := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A (MvPolynomial (Fin 2) A) k :=
    .of_algebraMap_eq fun a => IsScalarTower.algebraMap_apply A (w907624 b) k a
  have h' : ∀ j, algebraMap (MvPolynomial (Fin 2) A) k (X j) = 0 := h
  obtain ⟨D, hD⟩ := w660660 (T := w907624 b) Ideal.Quotient.mk_surjective (mkDerivation A fun _ => (1 : k))
    fun s hs => (w165437 _ _ (by
      rintro _ rfl
      refine ⟨by simp [Algebra.smul_def, h'], fun m => ?_⟩
      rw [← algebraMap_smul (w907624 b), Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_smul]) s
      (Ideal.Quotient.eq_zero_iff_mem.mp hs)).1
  exact ⟨D, (hD (X 0)).trans (mkDerivation_X _ _ _)⟩

end w614923
open w614923

theorem w614923 : w253541 := by
  rintro A A' B _ _ _ _ _ _ _ _ _ δ q hq hn b hb ⟨B', _, u, v, q', hu, w573381, huv, hq', rfl, hxy⟩
  algebraize [u, v, u.comp (algebraMap A B)]
  have : IsScalarTower A (w907624 b) B' := .of_algebraMap_eq' huv
  have : Algebra.FormallyUnramified A' (B ⧸ Ideal.span (.range δ)) := hn
  have : Algebra.FormallyUnramified A (B ⧸ Ideal.span (.range δ)) := .comp A A' _
  obtain ⟨d, hd⟩ := w528411 B' (δ.restrictScalars A)
  replace hd : ∀ s, d (u s) = u (δ s) := hd
  have hx : v (w037897 b 0) * v (w037897 b 1) = algebraMap A B' b := by
    rw [← map_mul, w624537]; exact congr($huv.symm b)
  obtain ⟨c, hc, hc'⟩ := w143003 hb (d (v (w037897 b 0))) (d (v (w037897 b 1))) (by
    have := congr(d $hx)
    rw [d.leibniz, d.map_algebraMap, add_comm] at this
    exact this)
  replace hc : d (v (w037897 b 0)) = v (w037897 b 0) * c := hc
  replace hc' : d (v (w037897 b 1)) = -(v (w037897 b 1) * c) := hc'
  have key : ∀ I : Ideal B', (∀ j, v (w037897 b j) * c ∈ I) → ∀ s, u (δ s) ∈ I := fun I hI s => by
    rw [← hd]
    refine w088531 (w907624 b) d I (w651890 d I (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)) _
    · exact hc ▸ hI 0
    · exact hc' ▸ I.neg_mem (hI 1)
  have hδ := key q' fun j => q'.mul_mem_right _ (hxy j)
  have w173639 : c ∉ q' := fun w173639 => by
    obtain ⟨D, hD⟩ := v466447 (b := b) (k := B' ⧸ q') fun j => Ideal.Quotient.eq_zero_iff_mem.mpr (hxy j)
    obtain ⟨D', hD'⟩ := w958936 B' D
    have z : ∀ a ∈ q', ∀ m : B' ⧸ q', a • m = 0 := fun a ha m => by
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_mul]
    have h1 := w165437 D' (.range fun j => v (w037897 b j) * c) (by
      rintro _ ⟨j, rfl⟩
      exact ⟨by rw [D'.leibniz, z _ w173639, z _ (hxy j), add_zero], z _ (q'.mul_mem_left _ w173639)⟩)
    have h2 := w163220 (.range δ) (D'.compAlgebraMap B) (by
      rintro _ ⟨s, rfl⟩
      exact h1 _ (key _ (fun j => Ideal.subset_span (Set.mem_range_self (f := fun j => v (w037897 b j) * c) j)) s))
    have h3 := w836126 B D' fun s => congr($h2 s)
    rw [← hD', h3] at hD
    exact zero_ne_one hD
  refine ⟨hδ, fun a => ⟨fun ⟨s, hs, h⟩ => ?_, fun ⟨e, he, r, h⟩ => ?_⟩⟩
  · have hle : Ideal.span (.range δ) ≤ ((Ideal.span (.range (w037897 b))).map v).comap u := by
      rw [Ideal.span_le]
      rintro _ ⟨s, rfl⟩
      exact key _ (fun j => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self j)))) s
    obtain ⟨t, ht, h'⟩ := w430614 (Ideal.span (.range (w037897 b))) q' (algebraMap A _ a) (u s) hs (by
      have := hle h
      rw [Ideal.mem_comap, map_mul] at this
      rwa [← IsScalarTower.algebraMap_apply])
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
    refine ⟨constantCoeff t, fun hm => ht ?_, ?_⟩
    · obtain ⟨h, k, e⟩ := split t
      rw [e]
      simp only [map_add, map_mul]
      refine q'.add_mem (q'.add_mem ?_ (q'.mul_mem_right _ (hxy 0))) (q'.mul_mem_right _ (hxy 1))
      exact congr($huv (constantCoeff t)) ▸ hm
    · obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h'
      choose w' hw' using fun j => Ideal.Quotient.mk_surjective (w j)
      rw [Fin.sum_univ_two, ← hw', ← hw'] at hw
      have : Ideal.Quotient.mk (Ideal.span {X 0 * X 1 - C b}) (w' 0 * X 0 + w' 1 * X 1) = Ideal.Quotient.mk _ (t * C a) := hw
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at this
      obtain ⟨p, hp⟩ := this
      exact ⟨constantCoeff p, by simpa [mul_comm, eq_comm] using congr(constantCoeff $hp)⟩
  · refine w430614 _ q' _ (c * algebraMap A B' e) (fun hm => (hq'.mem_or_mem hm).elim w173639 he) ?_
    have : d (v (w037897 b 0)) ∈ (Ideal.span (.range δ)).map u := w088531 B d _
      (fun s => by have := hd s ▸ Ideal.mem_map_of_mem u (Ideal.subset_span (Set.mem_range_self (f := δ) s)); exact this) _
    rw [← IsScalarTower.algebraMap_apply, mul_assoc, ← map_mul, h, map_mul, ← hx]
    convert Ideal.mul_mem_right (v (w037897 b 1) * algebraMap A B' r) _ this using 1
    rw [hc]; ring

end w439130.w893729.w052580
