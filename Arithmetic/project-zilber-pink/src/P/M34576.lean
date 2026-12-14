import P.M12150
import P.M63191
import P.M12715

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.v169275.P
open w581521.w397618 Matrix
open w581521.w397618.w534253 hiding X ext
open w933418 (w940399 Eqv v261831 w277309 v083616)

variable {P Q : ℕ → ValuationSubring ℂ → Prop}
theorem w283471 (h : w274932 P) (k : w274932 Q) : w274932 fun p V => P p V ∧ Q p V := by
  obtain ⟨⟨N, a, b⟩, N', c, d⟩ := h, k
  exact ⟨N * N', Nat.mul_pos a c, fun p hp n V v => ⟨b p hp (fun e => n (e.mul_right _)) V v, d p hp (fun e => n (e.mul_left _)) V v⟩⟩
theorem w346365 {T : w534253} (m : T.w558391) (it : w250404) {x : T.X} (h : m.v542217 w340002 x) : w274932 fun _ V => 1 ∉ m.v657442 V ⊤ → m.w300491 V x := by
  obtain ⟨S, a, -, N, b, c⟩ := it T m 0 {x} (fun _ e => e ▸ h) fun f k d z => by
    obtain ⟨P, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval w340002 m.z).le ((m.full f).1 k)
    have e : ∀ P : MvPolynomial m.κ w340002, (T.w868153 (MvPolynomial.aeval m.z P)).coeff 0 = algebraMap w340002 T.R (P.coeff 0) := fun P => by
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add P Q a b => simp [a, b]
      | mul_X P i _ => simp [w929262 (m.w617143 i), ← MvPolynomial.constantCoeff_eq]
    have q := (Polynomial.coeff_monomial_same 0 _).symm.trans ((congrArg (·.coeff 0) (w929262 d)).symm.trans (e P))
    have := z x rfl
    rw [q, AlgHom.commutes, map_eq_zero] at this
    rw [q, this, map_zero]
  exact ⟨N, b, fun p hp n V v o => by_contra fun k => o ((c p hp n V v).1 1 (fun s x => by simp) fun y e =>
    absurd ((c p hp n V v).2 y e) (a e ▸ k))⟩
theorem w248829 {D : w063846} {d e : ℕ} {α} (h : w940399 D D d α) (e0 : 0 < e) : w940399 D D (d * e) α := by
  obtain ⟨a, b, β, c, f, g, k⟩ := h
  have : ∀ q : ℚ, (d * q).den = 1 → ((d * e : ℕ) * q).den = 1 := fun q z => by
    rw [Nat.cast_mul, mul_right_comm, ← Rat.den_eq_one_iff _ |>.1 z, ← Int.cast_natCast e, ← Int.cast_mul, Rat.den_intCast]
  exact ⟨Nat.mul_pos a e0, b, β, c, f, g, fun i j => ⟨this _ (k i j).1, this _ (k i j).2⟩⟩

theorem w316940 {D : w063846} {M : ℕ} {γ : w473129 D.n} (h : γ ∈ D.w499190 M) : w940399 D D 1 (w277309 γ.1) := by
  have k := fun γ h => ((L.w229411 D M).2 γ (((L.w229411 D M).1 γ).1 h).1).2.2
  have e : ∀ a b : w473129 D.n, a * b = 1 → w277309 a.1 * w277309 b.1 = 1 := fun a b e =>
    (map_mul (Int.castRingHom ℚ).mapMatrix a.1 b.1).symm.trans (by rw [← Units.val_mul, e, Units.val_one, map_one])
  exact ⟨one_pos, k γ h, w277309 γ⁻¹.1, k _ (inv_mem h), e _ _ (inv_mul_cancel γ), e _ _ (mul_inv_cancel γ), fun i j =>
    ⟨by simp, by simp [-coe_units_inv]⟩⟩

theorem w599588 : w348219 := by
  classical
  intro sp _ co it w603763 w482155 nb cp de ta D 𝔱 ρ C M T o m on M0 w654583 is
  obtain ⟨K₀, π, s, d₀, sp⟩ := sp T m
  obtain ⟨d, F, -, co⟩ := co T m K₀ π s d₀
  obtain ⟨x, x1, w838305, de⟩ := de D 𝔱 ρ C M T o m on M0 w654583 is
  obtain ⟨v, v1, ta⟩ := ta D 𝔱 ρ C M T o m on M0 w654583 is x x1
  have al : ∀ f, T.ev x f ∈ w340002 := fun f => mem_algebraicClosure_iff.2 (((m.w159352 f).map_of_comp_eq
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict w340002 fun a => m.w349825 (S := w340002.toSubring.comap (T.ev x : T.R →+* ℂ))
      (fun c _ => show T.ev x _ ∈ w340002 by rw [AlgHom.commutes]; exact c.2) w838305 a.2) (T.ev x : T.R →+* ℂ) rfl).isAlgebraic.restrictScalars ℚ)
  obtain ⟨S, S1, w649985, it'⟩ := it T m (d + 2) {y | ∃ g, Commute (o.mat g) (w277309 ρ.ω) ∧ g • x = y} (by
    rintro _ ⟨g, -, rfl⟩ i
    rw [← inv_inv g, ← w001073]
    exact al _) fun f _ k z => de _ f k fun g c => z _ ⟨g, c, rfl⟩
  have := (w649985.insert x).to_subtype
  choose g g1 g2 using fun y : ↥(insert x S) => show ∃ g, Commute (o.mat g) (w277309 ρ.ω) ∧ g • x = y.1 from
    y.2.elim (fun e => ⟨1, by simp, (one_smul _ _).trans e.symm⟩) fun e => S1 e
  choose e he using fun g => (o.inj.2 _).1 ⟨g, rfl⟩
  have := Fintype.ofFinite ↥(insert x S)
  have e0 : 0 < e 1 * ∏ y, e (g y) := Nat.mul_pos (he 1).1 (Finset.prod_pos fun y _ => (he _).1)
  have e1 : ∀ y, w940399 D D (e 1 * ∏ y, e (g y)) (o.mat (g y)) := fun y => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ y), mul_left_comm]
    exact w248829 (he _) (Nat.mul_pos (he 1).1 (Finset.prod_pos fun y _ => (he _).1))
  have e2 := w248829 (he 1) (Finset.prod_pos (s := .univ) fun y _ => (he (g y)).1)
  generalize e 1 * ∏ y, e (g y) = e at e0 e1 e2
  have := d₀.1
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := Set.range fun q : ↥(insert x S) × m.κ => T.ev q.1 (m.z q.2)) (by
    rintro _ ⟨q, rfl⟩
    simp only [← g2]
    rw [← inv_inv (g _), ← w001073]
    exact (mem_algebraicClosure_iff.1 (al _)).isIntegral)
  obtain ⟨K, K1, K2, w513889⟩ : ∃ K, K₀ ≤ K ∧ FiniteDimensional ℚ K ∧ ∀ y ∈ insert x S, m.v542217 K y := ⟨K₀ ⊔ .adjoin ℚ
    (Set.range fun q : ↥(insert x S) × m.κ => T.ev q.1 (m.z q.2)), le_sup_left, IntermediateField.finiteDimensional_sup _ _,
    fun y a i => le_sup_right (a := K₀) (IntermediateField.subset_adjoin ℚ _ ⟨(⟨y, a⟩, i), rfl⟩)⟩
  obtain ⟨N, w314287, H⟩ := w283471 (w283471 (w283471 (sp K K1 K2).2 (cp D 𝔱 ρ C M T o m on M0 w654583 is)) (w283471 it' (w346365 m it w838305)))
    (nb D 𝔱 ρ M M0 w654583 on.2.1)
  refine ⟨K, e ^ 2, x, K2, pow_pos e0 2, x1, w513889 x (.inl rfl), N * e, Nat.mul_pos w314287 e0, fun p hp n V h => ?_⟩
  obtain ⟨⟨⟨w113447, cp⟩, ⟨w674330, w399631⟩, pt⟩, nb⟩ := H p hp (fun e => n (e.mul_right _)) V h
  replace pt := pt ((Ideal.ne_top_iff_one _).1 w113447.w844389.ne_top)
  have G : w161820 m V p := ⟨hp, K, π, s, (sp K K1 K2).1, w113447⟩
  have w612963 := fun σ => (nb σ).1 T.G o.mat m.Γ (fun g => by simpa only [one_mul, mul_one] using is.w499190 g)
    fun γ a => (o.inj.2 _).2 ⟨1, w316940 a⟩
  refine ⟨G, cp, pt, w612963, fun hK h κ _ r δ R tor => ?_⟩
  have mem : ∀ j g, w940399 D D e (o.mat g) → Commute (o.mat g) (w277309 ρ.ω) → g * δ j * g⁻¹ ∈ o.mat ⁻¹' ρ.H V p M (ρ.J (j.cast o.can.2)) :=
    fun j g a b => by
      rw [Set.mem_preimage, map_mul, map_mul]
      exact (nb _).2 h e _ _ _ ((hp.coprime_iff_not_dvd.2 fun e => n (e.mul_left _)).symm) a (by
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
  obtain ⟨F', -, w459039, w367924⟩ := co K V p K1 (sp K K1 K2).1 w113447 κ r R
  refine ⟨t, Φ, φ, fa, w603763 T m m V p κ κ r r G G R R o.can.1 cp x t δ Φ φ fa d F' S w459039 (w367924 1) w674330 fun y a =>
    ⟨w399631 y a, fun i => hK _ (w513889 y (.inr a) i) ((w399631 y a).1 i), fun j => ?_⟩⟩
  obtain ⟨γ, b, c⟩ := (T1 j).2 m.Γ le_rfl (by simp) (by simpa using hp.ne_one) _ (m1 j) _ (mem j _ (e1 ⟨y, .inr a⟩) (g1 _))
  refine ⟨_, c, γ⁻¹, inv_mem b, ?_⟩
  have q := g2 ⟨y, .inr a⟩
  generalize g ⟨y, .inr a⟩ = g at q
  obtain rfl : g • x = y := q
  simp [mul_smul, ← T.w067924, (T.w067924 _ _ _).trans (w166225 j)]

end w581521.v169275.P
