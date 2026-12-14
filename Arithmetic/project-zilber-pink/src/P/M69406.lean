import P.M55265
import P.M53412
set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w442963
open w380013 w380013.w442963 Polynomial
open Ideal (span mem_span_singleton)

variable {p : ℕ} {W : Type} [CommRing W]

theorem w746355 (w : w371044 p W) (g N : W[X]) (i d : ℕ) (f : W[X]) (hf : f.Monic) (hd : f.natDegree ≤ d)
    (h1 : ∀ a, (p : W) ∣ f.eval a → ¬ (p : W) ∣ g.eval a → ¬ (p : W) ∣ f.derivative.eval a)
    (h2 : ∀ a, f.eval a = 0 → ¬ (p : W) ∣ g.eval a → (p : W) ^ i ∣ N.eval a) :
    ∃ α β, g ^ (d * i) * N = f * α + C ((p : W) ^ i) * β := by
  induction' hn : f.natDegree using Nat.strong_induction_on with n ih generalizing f
  haveI := v202846 w.2.1 w.2.2.1.isPrime
  by_cases h : ∃ a, (p : W) ∣ f.eval a ∧ ¬ (p : W) ∣ g.eval a
  · obtain ⟨a₀, w747348, w583709⟩ := h
    haveI := w.2.1.2
    obtain ⟨a, r, e⟩ := HenselianRing.is_henselian (I := w584435 p W) f hf a₀ (mem_span_singleton.2 w747348) ((w539127 w (h1 a₀ w747348 w583709)).map _)
    have ga : ¬ (p : W) ∣ g.eval a := fun h => w583709 ((dvd_sub_right h).1 ((mem_span_singleton.1 e).trans (sub_dvd_eval_sub _ _ g)))
    have n1 := h2 a r ga
    have u := w539127 w (h1 a (by rw [r.eq_zero]; exact dvd_zero _) ga)
    obtain ⟨f, rfl⟩ := dvd_iff_isRoot.2 r
    have m := (monic_X_sub_C a).of_mul_monic_left hf
    rw [(monic_X_sub_C a).natDegree_mul m, natDegree_X_sub_C] at hn hd
    simp only [derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul,
      add_zero] at h1 h2 u
    obtain ⟨α, β, e⟩ := ih _ (by omega) f m (by omega) (fun b x y z => h1 b (x.mul_left _) y (dvd_add x (z.mul_left _)))
      (fun b x => h2 b (by rw [x, mul_zero])) rfl
    have := n1.mul_left (eval a (g ^ (d * i)))
    rw [← eval_mul, e, eval_add, eval_mul, eval_mul, eval_C, dvd_add_left (dvd_mul_right _ _), u.dvd_mul_left] at this
    obtain ⟨c, hc⟩ := this
    obtain ⟨γ, hγ⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := α)
    rw [hc, C_mul] at hγ
    exact ⟨γ, β + f * C c, by linear_combination e + f * hγ⟩
  · obtain ⟨k, _, _, _, q, hq⟩ := v163401 w
    have s := IsAlgClosed.splits (f.map q)
    obtain ⟨α, hα⟩ : f.map q ∣ g.map q ^ d := by
      refine dvd_trans ?_ (pow_dvd_pow _ (((card_roots' (f.map q)).trans natDegree_map_le).trans hd))
      nth_rewrite 1 [s.eq_prod_roots_of_monic (hf.map q)]
      rw [← Multiset.prod_replicate, ← Multiset.map_const']
      refine Multiset.prod_dvd_prod_of_dvd _ _ fun a ha => dvd_iff_isRoot.2 ?_
      obtain ⟨a, rfl⟩ := hq.1 a
      have := isRoot_of_mem_roots ha
      rw [IsRoot, eval_map, eval₂_hom, hq.2] at this ⊢
      exact not_not.1 fun z => h ⟨a, this, z⟩
    obtain ⟨α, rfl⟩ := map_surjective q hq.1 α
    obtain ⟨β, hβ⟩ : C (p : W) ∣ g ^ d - f * α := (C_dvd_iff_dvd_coeff _ _).2 fun j => (hq.2 _).1 (by
      rw [← coeff_map, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, hα, sub_self, coeff_zero])
    obtain ⟨γ, hγ⟩ := sub_dvd_pow_sub_pow (g ^ d) (C (p : W) * β) i
    rw [← hβ, sub_sub_cancel, hβ, mul_pow, ← pow_mul, ← C_pow] at hγ
    exact ⟨α * γ * N, β ^ i * N, by linear_combination N * hγ⟩

theorem v749107 (el : w760503) (hp : p.Prime) (w : w590302 p W) {A T S : Type} [CommRing A] [CommRing T] [CommRing S] [Algebra A T]
    [Algebra.Etale A T] (φ : T →+* S) (a : w590302 p S) (b : w377851 p (φ.comp (algebraMap A T))) (c : w583508 p ((w246276 p S).comp φ))
    (ζ : T →+* W) : ∃ z : S →+* W, z.comp φ = ζ := by
  obtain ⟨y, hy⟩ := c.v236714 ((w246276 p W).comp ζ) w522315.v665726
  obtain ⟨z, w617143, w020316⟩ := w083187 el hp a b w.2 w522315 (ζ.comp (algebraMap A T)) (y.comp (w246276 p S))
    (congrArg (·.comp (algebraMap A T)) hy)
  letI := (ζ.comp (algebraMap A T)).toAlgebra
  exact ⟨z, congrArg AlgHom.toRingHom (Algebra.FormallyUnramified.ext_of_iInf (R := A) (w584435 p W)
    (eq_bot_iff.2 fun x hx => v750018 w.2 (Ideal.mem_iInf.1 hx)) (g₁ := ⟨z.comp φ, RingHom.congr_fun w020316⟩) (g₂ := ⟨ζ, fun _ => rfl⟩)
    fun x => (RingHom.congr_fun w617143 _).trans (RingHom.congr_fun hy x))⟩

theorem v452872 {A S : Type} [CommRing A] [CommRing S] {η : A →+* S} (a : w590302 p S) (b : w377851 p η) : ∃ (T : Type) (_ : CommRing T)
    (_ : Algebra A T) (_ : Algebra.Etale A T) (φ : T →+* S), φ.comp (algebraMap A T) = η ∧ w583508 p ((w246276 p S).comp φ) := by
  obtain ⟨f, f1, f2⟩ := b
  obtain ⟨T, _, _, c, c1, c2, w915672, w905775⟩ := w726954.w277219 (w246276 p A) Ideal.Quotient.mk_surjective f f1
  letI := η.toAlgebra
  haveI := a.2
  obtain ⟨φ, hφ⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (R := A) (A := T) (I := w584435 p S)
    ⟨c, RingHom.congr_fun (w915672.trans f2)⟩
  refine ⟨T, _, _, c1, φ, φ.comp_algebraMap, ?_⟩
  rw [show (w246276 p S).comp φ = c from congrArg AlgHom.toRingHom hφ]
  rw [Ideal.mk_ker, Ideal.map_span, Set.image_singleton, map_natCast] at w905775
  refine ⟨c2, fun x => ⟨fun h => mem_span_singleton.1 (w905775 h), ?_⟩⟩
  rintro ⟨y, rfl⟩
  rw [map_mul, map_natCast, w522315.v665726, zero_mul]

theorem rep {A T B κ : Type} [CommRing A] [CommRing T] [CommRing B] [Algebra A T] (P : StandardEtalePresentation A T)
    (ι : A →+* B) (x : κ → B) (F : MvPolynomial κ T) : ∃ (K : ℕ) (N : B[X]), ∀ (D : Type) [CommRing D] (ζ : T →+* D) (e : B →+* D),
      e.comp ι = ζ.comp (algebraMap A T) → ζ (aeval P.x P.g) ^ K * F.eval₂ ζ (e ∘ x) = N.eval₂ e (ζ P.x) := by
  have key : ∀ (D : Type) [CommRing D] (ζ : T →+* D) (e : B →+* D), e.comp ι = ζ.comp (algebraMap A T) →
      ∀ r : A[X], (r.map ι).eval₂ e (ζ P.x) = ζ (aeval P.x r) := fun D _ ζ e h r => by rw [aeval_def, hom_eval₂, eval₂_map, h]
  induction F using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨r, n, h⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x c
    exact ⟨n, r.map ι, fun D _ ζ e he => by rw [key D ζ e he, ← h, MvPolynomial.eval₂_C, map_mul, map_pow, mul_comm]⟩
  | add u v h1 h2 =>
    obtain ⟨K, N, h1⟩ := h1
    obtain ⟨K', N', h2⟩ := h2
    refine ⟨K + K', P.g.map ι ^ K' * N + P.g.map ι ^ K * N', fun D _ ζ e he => ?_⟩
    simp only [eval₂_add, eval₂_mul, eval₂_pow, key D ζ e he, ← h1 D ζ e he, ← h2 D ζ e he, MvPolynomial.eval₂_add]
    ring
  | mul_X u i h =>
    obtain ⟨K, N, h⟩ := h
    exact ⟨K, N * C (x i), fun D _ ζ e he => by
      rw [eval₂_mul, eval₂_C, ← h D ζ e he, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, mul_assoc]; rfl⟩

theorem w884758 (el : w760503) : w214240 := fun p W _ m U w κ O _ y v 𝒪 i w382937 H F hF => by
  obtain ⟨T, _, _, _, φ, w143137, w864767⟩ := v452872 U.pad U.w368920
  have ap : ∀ (k : ℕ) r, ∃ z, (p : U.S) ^ k ∣ r - φ z := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro r
      obtain ⟨z, e⟩ := w864767.1 (w246276 p _ r)
      obtain ⟨s, hs⟩ := w522315.eq.1 e.symm
      obtain ⟨z', t, ht⟩ := ih s
      exact ⟨z + p * z', t, by rw [map_add, map_mul, map_natCast]; linear_combination hs + p * ht⟩
  obtain ⟨F', R, rfl⟩ : ∃ (F' : MvPolynomial κ T) (R : _), F = F'.map φ + MvPolynomial.C ((p : U.S) ^ i) * R := by
    clear hF
    induction F using MvPolynomial.induction_on with
    | C c =>
      obtain ⟨z, t, e⟩ := ap i c
      exact ⟨.C z, .C t, by rw [MvPolynomial.map_C, ← map_mul, ← map_add, ← e, add_sub_cancel]⟩
    | add a b h1 h2 =>
      obtain ⟨F, R, rfl⟩ := h1
      obtain ⟨F', R', rfl⟩ := h2
      exact ⟨F + F', R + R', by rw [map_add]; ring⟩
    | mul_X a j h =>
      obtain ⟨F, R, rfl⟩ := h
      exact ⟨F * .X j, R * .X j, by rw [map_mul, MvPolynomial.map_X]; ring⟩
  simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_map] at hF ⊢
  simp only [map_pow, map_natCast, dvd_add_left (dvd_mul_right _ _)] at hF ⊢
  haveI := w382937.isPrime
  obtain ⟨s, s0, ⟨⟨P⟩⟩⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := MvPolynomial (Fin m) W) ((w584435 p O).comap (y.comp φ))
  let t := Ideal.Quotient.mk (span {(p : O) ^ i})
  have t0 : ∀ x, t x = 0 ↔ (p : O) ^ i ∣ x := fun _ => Ideal.Quotient.eq_zero_iff_mem.trans mem_span_singleton
  have w592866 : IsUnit ((t.comp (y.comp φ)) s) := by
    obtain ⟨b, c, hc, e⟩ := w382937.exists_inv s0
    refine isUnit_of_mul_isUnit_right (x := t b) (w841299 (w309934 (p := p) (i := i) (by
      rw [← map_natCast t, ← map_pow, t0])) isUnit_one ?_)
    rw [← map_one t, ← e, map_add, map_mul, ← map_natCast t]
    exact (map_dvd t (mem_span_singleton.1 hc)).trans (add_sub_cancel_left _ _).symm.dvd
  let ξ : Localization.Away s →+* _ := IsLocalization.Away.lift s w592866
  have w403721 : ξ.comp (algebraMap T _) = t.comp (y.comp φ) := IsLocalization.Away.lift_comp s w592866
  have w731930 := IsScalarTower.algebraMap_eq (MvPolynomial (Fin m) W) T (Localization.Away s)
  let ι : MvPolynomial (Fin m) W →+* MvPolynomial (Fin m ⊕ κ) W := (MvPolynomial.rename Sum.inl).toRingHom
  obtain ⟨K, N, hN⟩ := rep P ι (fun k => .X (.inr k)) (F'.map (algebraMap T _))
  let e := t.comp (MvPolynomial.eval₂Hom (y.comp U.j) (Sum.elim (y ∘ U.t) v))
  have he : e.comp ι = ξ.comp (algebraMap _ _) := by
    rw [w731930, ← RingHom.comp_assoc, w403721, RingHom.comp_assoc _ _ t, RingHom.comp_assoc _ _ t, RingHom.comp_assoc _ _ y, w143137]
    exact congrArg t.comp (MvPolynomial.ringHom_ext (fun c => by simp [ι]) fun j => by simp [ι])
  have z : ((P.g.map ι ^ (P.f.natDegree * i) * N) %ₘ P.f.map ι).map e = 0 := Polynomial.ext fun j => by
    rw [coeff_map, coeff_zero]
    refine (t0 _).2 (H _ fun o ho => ?_)
    have w430807 : (MvPolynomial.eval (Sum.elim o.1 o.2)).comp ι = MvPolynomial.eval o.1 :=
      MvPolynomial.ringHom_ext (fun c => by simp [ι]) fun j => by simp [ι]
    obtain ⟨α, β, h⟩ := w746355 w (P.g.map (MvPolynomial.eval o.1)) (N.map (MvPolynomial.eval (Sum.elim o.1 o.2))) i P.f.natDegree
      (P.f.map (MvPolynomial.eval o.1)) (P.monic_f.map _) natDegree_map_le (fun a h1 h2 h3 => by
        obtain ⟨p₁, p₂, n, c⟩ := P.cond
        have := congrArg (eval₂ (MvPolynomial.eval o.1) a) c
        simp only [derivative_map, eval_map] at h1 h2 h3
        rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_pow] at this
        exact w780076 w.2.2.1.isPrime ((this ▸ dvd_add (h3.mul_right _) (h1.mul_right _) :).trans ((w539127 w h2).pow n).dvd))
      fun a h1 h2 => by
        letI := (MvPolynomial.eval o.1).toAlgebra
        rw [eval_map] at h1 h2 ⊢
        let ζ := (P.P.lift a ⟨h1, w539127 w h2⟩).comp P.equivRing.toAlgHom
        have w650935 : ζ P.x = a := (congrArg (P.P.lift a ⟨h1, w539127 w h2⟩) P.equivRing_x).trans (P.P.lift_X a _)
        obtain ⟨z, hz⟩ := v749107 el w.1 w.2.1 φ U.pad (w143137 ▸ U.w368920) w864767 (ζ.toRingHom.comp (algebraMap T _))
        have w617143 : z.comp (MvPolynomial.eval₂Hom U.j U.t) = MvPolynomial.eval o.1 := by
          rw [← w143137, ← RingHom.comp_assoc, hz, RingHom.comp_assoc, ← w731930]; exact ζ.comp_algebraMap
        have := hN W ζ.toRingHom _ (w430807.trans ζ.comp_algebraMap.symm)
        rw [show ζ.toRingHom P.x = a from w650935, MvPolynomial.eval₂_map, ← hz,
          show ⇑(MvPolynomial.eval (Sum.elim o.1 o.2)) ∘ (fun k => MvPolynomial.X (Sum.inr k)) = o.2 from
            _root_.funext fun k => by simp] at this
        rw [← this]
        exact (hF o ho z (RingHom.ext fun c => by simpa using RingHom.congr_fun w617143 (.C c))
          (funext fun j => by simpa using RingHom.congr_fun w617143 (.X j))).mul_left _
    rw [← coeff_map, map_modByMonic _ (P.monic_f.map ι), Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_map,
      Polynomial.map_map, w430807, h, add_modByMonic, self_mul_modByMonic (P.monic_f.map _), zero_add, C_mul', smul_modByMonic,
      coeff_smul]
    exact dvd_mul_right _ _
  have key : ∀ r, (Polynomial.map ι r).eval₂ e (ξ P.x) = ξ (aeval P.x r) := fun r => by rw [aeval_def, hom_eval₂, eval₂_map, he]
  have := congrArg (eval₂ e (ξ P.x)) (modByMonic_add_div (P.g.map ι ^ (P.f.natDegree * i) * N) (P.f.map ι))
  have un := P.hasMap.2.map ξ
  rw [eval₂_add, ← eval_map, z, eval_zero, zero_add, eval₂_mul, key, P.hasMap.1, map_zero, zero_mul, eval₂_mul, eval₂_pow, key,
    ← hN _ ξ e he, eq_comm, (un.pow _).mul_right_eq_zero, (un.pow _).mul_right_eq_zero, MvPolynomial.eval₂_map, w403721] at this
  rw [← t0, MvPolynomial.eval₂_comp_left, ← this]
  congr 1
  ext k; simp [e]

end w581521.w556393.w442963
