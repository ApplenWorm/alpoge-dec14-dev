import P.M97992
import P.M15436
import P.M34576

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.v169275.P
open w581521.w397618 Matrix
open w581521.w397618.w534253 hiding X ext
open w933418 (w940399 Eqv v261831 w277309 v083616)
variable {Fs : ℕ → ℕ} {w886607 : w911996}

theorem w637549 {D : w063846} {𝔱 : w508236 D.n} {C : D.v410370} {M : ℕ} {T : w534253} {o : w057085 T D} {m : T.w558391} (w313416 : One D 𝔱) (hM : 0 < M)
    (h3 : 3 ∣ M) (hIs : Is o 1 C M m) : m.w388782 ⊤ := by
  classical
  have hns : ∀ i, ∃ (N : ℕ) (b : (m.κ →₀ ℕ) → MvPolynomial m.κ w340002), MvPolynomial.X i ^ N -
      ∑ c ∈ m.χ, b c * MvPolynomial.monomial c 1 ∈ RingHom.ker (MvPolynomial.aeval m.z : MvPolynomial m.κ w340002 →ₐ[w340002] T.R) := by
    intro i
    refine w409945 _ m.χ (fun w hw w295639 => ?_) i
    by_contra hw0
    obtain ⟨c, hc, w351557⟩ := w099508 w313416 hM h3 hIs w hw0 fun P hP => hw P hP
    have := w295639 c hc
    rw [MvPolynomial.aeval_monomial, map_one, one_mul] at this
    exact (Finsupp.prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (w351557 i hi)) this
  choose N b hb using hns
  have w207513 : ∀ i, ∀ c ∈ m.χ, MvPolynomial.aeval m.z (b i c) ∈ m.A ⊤ ⊤ := by
    intro i c hc
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine sum_mem fun μ hμ => mul_mem ?_ (prod_mem fun j _ =>
      pow_mem (show m.z j ∈ m.A ⊤ ⊤ from Subring.subset_closure (Or.inr ⟨j, rfl⟩)) _)
    refine (show _ ∈ m.A ⊤ ⊤ from Subring.subset_closure (Or.inl ?_))
    refine Subring.mem_map.2 ⟨(b i c).coeff μ, ?_, rfl⟩
    exact ⟨trivial, by simp⟩
  intro i
  refine ⟨N i, fun c => if hc : c ∈ m.χ then (⟨MvPolynomial.aeval m.z (b i c), w207513 i c hc⟩ : m.A ⊤ ⊤) else 0, ?_⟩
  have h1 := hb i
  rw [RingHom.mem_ker, map_sub, map_pow, MvPolynomial.aeval_X, map_sum, sub_eq_zero] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun c hc => ?_
  dsimp only
  rw [dif_pos hc, map_mul, MvPolynomial.aeval_monomial, map_one, one_mul]
  rfl
theorem w940181 (w779923 : w399838.w265480 Fs) (w124419 : w399838.M.w830746 Fs) : w399838.M.w162231 (w399838.w733626 Fs) w886607 := fun _ _ _ _ _ T _ m w608293 w398963 z =>
  w399838.M.w527014 ((w124419 T m w608293 z.v388347.1).2.2 (w637549 w398963.1 z.w570199.1 z.w570199.2.1 z.is)) (w779923.w382937 1)

theorem w069509 (w779923 : w399838.w265480 Fs) (w603763 : w600981) (w482155 : w925875) (ta : w719686) (sp : w399838.M.w536639 Fs) (it : w399838.M.w250404 Fs) (de : w399838.M.w978167 Fs w886607)
    (w099518 : w399838.M.w342847 Fs w886607) (w124419 : w399838.M.w830746 Fs) (nb : w399838.M.w375998 Fs) : w399838.M.w790561 (w399838.w733626 Fs) w886607 := by
  classical
  intro D 𝔱 ρ C M T o m w608293 w398963 z
  have ch := w779923.v157470 z.sd.1
  obtain ⟨M0, w654583, is, -⟩ := z.w570199
  have on := w398963.1
  have m0 := z.v388347.1
  obtain ⟨π, s, d, F, dl, -, sp⟩ := sp T m w608293 z.v388347
  have d2 := w779923.mul (Fs w608293) (a := 2) (c := Fs w608293)
  obtain ⟨x, x1, xs, de⟩ := de D M T o m (Fs (Fs w608293)) z.w857745.up 𝔱 ρ w398963.up
  have w838305 := xs.v343061
  obtain ⟨v, v1, ta⟩ := ta D 𝔱 ρ C M T o m on M0 w654583 is x x1
  have al : ∀ f, T.ev x f ∈ w340002 := fun f => mem_algebraicClosure_iff.2 (((m.w159352 f).map_of_comp_eq
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict w340002 fun a => m.w349825 (S := w340002.toSubring.comap (T.ev x : T.R →+* ℂ))
      (fun c _ => show T.ev x _ ∈ w340002 by rw [AlgHom.commutes]; exact c.2) w838305 a.2) (T.ev x : T.R →+* ℂ) rfl).isAlgebraic.restrictScalars ℚ)
  obtain ⟨S, hS⟩ : ∃ S : Set T.X, S = {y | ∃ g, w399838.w599178 (Fs (Fs (Fs w608293))) (o.mat g) ∧ Commute (o.mat g) (w277309 ρ.ω) ∧ g • x = y} := ⟨_, rfl⟩
  have w513889 : ∀ y ∈ S, w399838.M.w220291 m (Fs (Fs (Fs (Fs (Fs w608293))))) y := fun y a => by
    obtain ⟨g, u, -, rfl⟩ := hS.le a
    exact ((w124419 T m (Fs (Fs (Fs (Fs w608293)))) m0.up).1 m g m0.up ((w099518 (Fs (Fs (Fs w608293))) T D D o 1 M m z.w857745.up).1 D 1 M m g _ z.w857745.up u
      (by rw [mul_one, one_mul]))).2.2.1 x xs.up
  have it' := it T m (Fs (Fs (Fs (Fs (Fs w608293))))) m0.up (d + 2) (by omega) S w513889 fun f a k u =>
    de (d + 2) (by omega) f a k fun g b c => u _ (hS.ge ⟨g, b, c, rfl⟩)
  obtain ⟨K1, sp⟩ := sp (Fs (Fs (Fs (Fs (Fs w608293))))) (by omega)
  have e1 : ∀ g, w399838.w599178 (Fs (Fs (Fs w608293))) (o.mat g) → w940399 D D (Fs (Fs (Fs (Fs w608293)))).factorial (o.mat g) := fun g a =>
    w399838.M.w453312 w779923 (w399838.M.w899648 z.sd) a ((o.inj.2 _).1 ⟨g, rfl⟩).choose_spec
  have e0 := (Fs (Fs (Fs (Fs w608293)))).factorial_pos
  have el := w779923.v236714 (Fs (Fs (Fs (Fs w608293)))) (a := (Fs (Fs (Fs (Fs w608293)))))
  generalize (Fs (Fs (Fs (Fs w608293)))).factorial = e at e0 e1 el
  have e2 : w940399 D D e (o.mat 1) := by
    have := w248829 (w316940 (one_mem (D.w499190 M))) e0
    rwa [one_mul, show w277309 (1 : w473129 D.n).1 = o.mat 1 from (Matrix.map_one _ Int.cast_zero Int.cast_one).trans (map_one _).symm] at this
  have w694113 := w779923.pow (Fs (Fs (Fs (Fs (Fs w608293))))) (a := e) (c := 2)
  refine ⟨e ^ 2, x, by omega, pow_pos e0 2, x1, xs.up, fun p hp n V h => ?_⟩
  obtain ⟨w113447, co⟩ := sp p hp (by omega) V h
  have cp := (w124419 T m w608293 m0).2.2 (w637549 on M0 w654583 is) p hp (by omega) V h
  have w674330 := it' p hp (by omega) V h
  have w399631 := fun y a => (w513889 y a).v749107 p hp (by omega) V h
  have pt := xs.v749107 p hp (by omega) V h
  have nb := nb D 𝔱 ρ M w608293 z.sd w398963 z.v836415 p hp (by omega) V h
  have G : w161820 m V p := ⟨hp, _, π, s, K1, w113447⟩
  have w612963 := fun σ => (nb σ).1 T.G o.mat m.Γ (fun g => by simpa only [one_mul, mul_one] using is.w499190 g)
    fun γ a => (o.inj.2 _).2 ⟨1, w316940 a⟩
  refine ⟨G, cp, pt, w612963, fun hK h κ _ r δ R tor => ?_⟩
  have mem : ∀ j g, w940399 D D e (o.mat g) → Commute (o.mat g) (w277309 ρ.ω) → g * δ j * g⁻¹ ∈ o.mat ⁻¹' ρ.H V p M (ρ.J (j.cast o.can.2)) :=
    fun j g a b => by
      rw [Set.mem_preimage, map_mul, map_mul]
      exact (nb _).2 h e _ _ _ (Nat.coprime_of_lt_prime e0.ne' (by omega) hp).symm a (by
        rw [← map_mul, mul_inv_cancel, map_one]) b (tor j)
  have m1 := fun j => mem j 1 e2 (by simp)
  simp only [one_mul, inv_one, mul_one] at m1
  choose t l l1 w079641 w166225 w285968 w924829 using fun j => ta (δ j) (tor j).2.1
  have lv : ∀ j i, V.valuation (l j (ρ.J i)) = if i = j.cast o.can.2 then V.valuation p else 1 := fun j i => by
    have := (tor j).2.2.2 _ (if i = j.cast o.can.2 then 1 else 0) _ (ρ.e.ne_zero (ρ.J i, 0)) (by
      rw [ρ.wt]; simp [eq_comm]) (l1 j _)
    split_ifs at this ⊢ <;> simpa using this
  have T1 := fun j => w482155 T m m V p κ κ r r G G R R o.can.1 cp _ (w612963 _) _ (m1 j) (t j) x (by
      obtain ⟨i, z⟩ := w663301 pt
      have q := w165163 (t j) (δ j • x) i
      rw [w166225, ← inv_inv (δ j), ← w001073] at q
      rw [eq_div_of_mul_eq (right_ne_zero_of_mul (q ▸ (w626910.1 z).1)) q.symm]
      exact div_mem (al _) (al _))
    (by simpa [lv] using congrArg V.valuation (w079641 j)) ⟨pt, (w166225 j).symm ▸ pt⟩
  choose Φ φ pf using fun j => (T1 j).1
  have fa : w889322 p r x t δ Φ φ := ⟨pf, ⟨pt, fun j => ⟨w166225 j, fun i => w924829 i _ (tor j).2.1⟩⟩, v, fun j i => l j (ρ.J (i.cast o.can.2)), v1,
    fun j i => ⟨w285968 j _ (pf j).pb i, (lv j _).trans (if_congr (Fin.cast_inj _) rfl rfl)⟩⟩
  obtain ⟨F', -, w459039, w367924⟩ := co κ r R
  refine ⟨t, Φ, φ, fa, w603763 T m m V p κ κ r r G G R R o.can.1 cp x t δ Φ φ fa d F' S w459039 (w367924 1) w674330 fun y a =>
    ⟨w399631 y a, fun i => hK _ ((w513889 y a).w091031 (by omega) i) ((w399631 y a).1 i), fun j => ?_⟩⟩
  obtain ⟨g, w586492, g1, rfl⟩ := hS.le a
  obtain ⟨γ, b, c⟩ := (T1 j).2 m.Γ le_rfl (by simp) (by simpa using hp.ne_one) _ (m1 j) _ (mem j _ (e1 g w586492) g1)
  refine ⟨_, c, γ⁻¹, inv_mem b, ?_⟩
  simp [mul_smul, ← T.w067924, (T.w067924 _ _ _).trans (w166225 j)]
end w581521.v169275.P
