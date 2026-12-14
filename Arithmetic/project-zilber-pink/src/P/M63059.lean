import P.M12112

set_option autoImplicit false
noncomputable section
namespace w581521.H.w752667
open MvPolynomial w581521.H.w068517 w581521.H.w638885 w581521.w063846 w810138.w250134
open w810138.F (v343061)
variable {D : w063846} {C : D.v410370} {ζ : ℂ} {m m' l Y n : ℕ} {K L F : Type} [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]
  [Field F] [CharZero F] [IsAlgClosed F] {Λ : w046264 C ζ m l Y} {I : v167553 C m'} {p : w295602 D.n ℝ} {Ψ w280407 : Finset K} {t : Fin n → K}
  {N e M ν : ℕ} {a : K → ℕ} {i : K →+* L} {J : L →+* ℂ} {T : Fin 1 ⊕ Fin n → L} {u : Option (Fin (C.r 3)) → L} {V : Λ.A → L}
  {s : K → Fin m'} {s' : Fin n → Fin m'} {b : Option (Fin (C.r 3)) → K}

theorem w681150 {k : ℕ} {A B : w427199 k ℤ} (h : w217210 l (A * B) (B * A)) : Commute (w293067 l A) (w293067 l B) := by
  show (Int.castRingHom (ZMod l)).mapMatrix A * (Int.castRingHom (ZMod l)).mapMatrix B =
    (Int.castRingHom (ZMod l)).mapMatrix B * (Int.castRingHom (ZMod l)).mapMatrix A
  rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
  exact Matrix.ext fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 (h i j)

theorem v568754.v749107 (S : v568754 Λ I.c₀ p Ψ t N e M ν a i J T u V) (tr : ∀ P : Polynomial K, P.eval₂ i (T (.inl 0)) = 0 → P = 0) (h0 : Ψ ⊆ w280407)
    (hb : ∀ o, b o ∈ w280407 ∧ M * u o = i (b o)) (hV : ∀ x, V x ∈ w455416 u) {ξ : Fin m' → F} (G : w892023 Λ F) (ok : G.v364617 I ξ) (z0 : ξ I.z ≠ 0)
    (r1 : ∀ f : MvPolynomial w280407 ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => ξ (s ψ.1)) f = 0)
    (r2 : ∀ o, ξ (s (b o)) = M * ξ (o.elim I.ζ (I.u false))) (w080042 : ∀ r, ξ (s (t r)) = ξ I.z ^ a (t r) * ξ (s' r)) :
    ∃ (φ : w455416 T →+* F) (g : Λ.G), (∀ x, φ x ∈ w455416 ξ) ∧ val φ (T (.inl 0)) ^ (e * Nat.card Λ.G) = ξ I.z ∧
      (∀ r, ∃ k, val φ (up T (e * Nat.card Λ.G) r) = ξ k) ∧ (∀ ψ ∈ Ψ, val φ (N * i ψ) = N * ξ (s ψ)) ∧
      ∀ x, val φ (ν * V x) = ν * Λ.w731930 g (G.U false) x := by
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq (ξ I.z) S.e0
  have w416359 : τ ≠ 0 := fun h => z0 (by rw [← hτ, h, zero_pow S.e0.ne'])
  obtain ⟨w, hw⟩ : ∃ w : w280407 ⊕ Option (Fin (C.r 3)) ⊕ Fin 1 ⊕ Fin n → L, w = Sum.elim (fun ψ : w280407 => i ψ) (Sum.elim u T) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ := v735154 (Polynomial.eval₂RingHom (i.comp (w059768 (Subtype.val : w280407 → K))) (T (.inl 0)))
    (Polynomial.eval₂RingHom (w059768 fun ψ : w280407 => ξ (s ψ)) τ) (fun f h => by
      have := tr (f.map (w059768 Subtype.val)) ((Polynomial.eval₂_map _ _ _).trans h)
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
      exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_left (r1 _ ((Polynomial.coeff_map (w059768 _) k).symm.trans
        (congrArg (·.coeff k) this))) _) (w := w)
    (w' := Sum.elim (fun ψ : w280407 => ξ (s ψ)) (Sum.elim (fun o => ξ (o.elim I.ζ (I.u false))) (Sum.elim (fun _ => τ) fun r => ξ (s' r)))) (by
      subst hw
      rintro (ψ | o | r | r)
      · exact ⟨1, .C (X ψ), by simp [w059768]⟩
      · exact ⟨M, .C (X ⟨_, (hb o).1⟩), by simp [w059768, S.M0.ne', (hb o).2, r2]⟩
      · exact ⟨1, .X, by simp [Subsingleton.elim r 0]⟩
      · exact ⟨.X ^ (e * Nat.card Λ.G * a (t r)), .C (X ⟨_, h0 (S.tow.2.1 r)⟩), by simp [w416359], by simp [w059768, S.mon r],
          by simp only [map_pow, pow_mul _ _ (a (t r))]; simp [w059768, w080042, ← hτ]⟩)
  have w317680 := w237514 w
  have m1 : ∀ ψ ∈ Ψ, i ψ ∈ w455416 w ∧ val φ (i ψ) = ξ (s ψ) := fun ψ h => by
    subst hw; exact ⟨w317680 (.inl ⟨ψ, h0 h⟩), hφ (.inl ⟨ψ, h0 h⟩)⟩
  have w066881 : ∀ o, u o ∈ w455416 w ∧ val φ (u o) = ξ (o.elim I.ζ (I.u false)) := fun o => by
    subst hw; exact ⟨w317680 (.inr (.inl o)), hφ (.inr (.inl o))⟩
  have w894543 : ∀ r, T r ∈ w455416 w ∧ val φ (T r) = Sum.elim (fun _ => τ) (fun r => ξ (s' r)) r := fun r => by
    subst hw; exact ⟨w317680 (.inr (.inr r)), hφ (.inr (.inr r))⟩
  have le : w455416 T ≤ w455416 w := fun _ => w880779 (.id L) fun r => (w894543 r).1
  have w575652 : ∀ x, V x ∈ w455416 w := fun x => w880779 (.id L) (fun o => (w066881 o).1) (hV x)
  have w569478 : ∀ x ∈ w455416 T, val (φ.comp (Subring.inclusion le)) x = val φ x := fun x h => (w273828 _ h).trans (w273828 φ (le h)).symm
  obtain ⟨g, hg⟩ := spec S.hm S.hz Λ S.hp S.p0 (ok.1.2 false).1 (ok.1.2 false).2.1 J (fun o => (S.ju o).1) (fun x => (S.w888800 x).1)
    (G.j.comp φ) (fun o => (w066881 o).1) w575652 fun o => by
      rw [w241358, (w066881 o).2]
      cases o
      exacts [ok.1.1, (ok.1.2 false).2.2 _]
  have e1 := (congrArg (· ^ _) ((w569478 _ (w237514 T _)).trans (w894543 (.inl 0)).2)).trans hτ
  refine ⟨φ.comp (Subring.inclusion le), g, fun x => ?_, e1, Sum.forall.2 ⟨fun _ => ⟨_, (v855644 _ (w237514 T _) _).trans e1⟩,
    fun r => ⟨_, (w569478 _ (w237514 T _)).trans (w894543 (.inr r)).2⟩⟩, fun ψ h => ?_, fun x => ?_⟩
  · rw [← v013988, w569478 _ x.2]
    refine w880779 (.id F) (fun k => hφ k ▸ ?_) (w606148 φ (w237514 w) (le x.2) (le x.2))
    rcases k with ψ | o | r | r
    exacts [w237514 _ _, w237514 _ _, w821451 S.e0 (hτ ▸ w237514 _ _), w237514 _ _]
  · rw [w569478 _ (S.w327397 h), v939105 φ (natCast_mem _ _) (m1 ψ h).1, v009364, (m1 ψ h).2]
  · rw [w569478 _ (S.w888800 x).2, v939105 φ (natCast_mem _ _) (w575652 x), v009364]
    exact congrArg _ (G.j.injective (((w241358 φ G.j _).symm.trans (hg x)).trans (ok.2 false _).symm))

theorem v568754.v817012 (S : v568754 Λ I.c₀ p Ψ t N e M ν a i J T u V) (w606828 : w334258) (w050328 : w193571) (pu : w952300) (w723203 : w581521.N.w632331) (w133764 : w170503 C)
    {x} {k : w870640} [NumberField k] {y : Fin m' → k} {U N₀ v} {P NF j : ℕ} (loc : w588642 I ζ x fun i => y i) (ad : w261936 D U (x false))
    (pr : D.v547096 U N₀ v) (lp : l.Prime) (z0 : (y I.z : ℂ) ≠ 0) {O : ValuationSubring ℂ} (w983405 : ∀ i, (y i : ℂ) ∈ O)
    (w875373 : ∀ ψ ∈ Ψ, a ψ ≤ P ∧ O.valuation (y (s ψ)) = O.valuation (y I.z) ^ a ψ) {π : k} (w641158 : O.valuation π < 1)
    (w382937 : ∀ z ∈ k, O.valuation z < 1 → O.valuation z ≤ O.valuation π) (w569478 : O.valuation (y I.z) = O.valuation π ^ j) (w526082 : ¬ l ∣ j)
    (fr : ∀ O : ValuationSubring ℂ, O.valuation (NF : ℂ) = 1 → (∀ c, v343061 (C.θ 3) I.c₀ p c ∈ O) →
      (∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, v343061 (C.θ 3) I.c₀ p c) = 1) →
      ∀ ω ω', (∀ a, O.valuation (Λ.U I.c₀ p (a, ω) - Λ.U I.c₀ p (a, ω')) < 1) → ω = ω')
    (u1 : O.valuation ((N * M * ν * NF : ℕ) : ℂ) = 1) (w780697 : O.valuation ((e * Nat.card Λ.G : ℕ) : ℂ) = 1)
    (w991243 : O.valuation ((N * (e * Nat.card Λ.G * P).factorial : ℕ) : ℂ) = 1)
    (top : ∀ x x', V x ≠ V x' → ∃ (Q : Polynomial (MvPolynomial _ ℤ)) (μ : _ →₀ ℕ), Q.eval₂ (w059768 T) (ν * (V x - V x')) = 0 ∧
      μ.degree = (Q.coeff 0).totalDegree ∧ O.valuation (((∏ i, (μ i).factorial : ℕ) * (Q.coeff 0).coeff μ).natAbs : ℂ) = 1)
    {ξ : Fin m' → F} (G : w892023 Λ F) (ev : w455416 ξ →+* ℂ) (gt : G.w186797 I (val ev) x) (hy : ∀ i, val ev (ξ i) = y i) (mU : ∀ x, G.U false x ∈ w455416 ξ)
    (φ : w455416 T →+* F) (g : Λ.G) (w085608 : ∀ x, φ x ∈ w455416 ξ) (f1 : val φ (T (.inl 0)) ^ (e * Nat.card Λ.G) = ξ I.z)
    (f2 : ∀ r, ∃ k, val φ (up T (e * Nat.card Λ.G) r) = ξ k) (w207706 : ∀ ψ ∈ Ψ, val φ (N * i ψ) = N * ξ (s ψ))
    (w816711 : ∀ x, val φ (ν * V x) = ν * Λ.w731930 g (G.U false) x) : ∃ s : Finset (w455416 ξ), ∀ (τ : F ≃+* F) g, (∀ i, τ (ξ i) = ξ i) →
      (∀ a ∈ s, O.valuation (val ev (τ a - a)) < 1) → (∀ a, τ (G.U false a) = Λ.w731930 g (G.U false) a) → w145145 Λ (w293067 l v) g := by
  classical
  have nz : ∀ {r : ℕ}, O.valuation (r : ℂ) = 1 → (r : ℂ) ≠ 0 := fun h => O.valuation.ne_zero_iff.1 (h.trans_ne one_ne_zero)
  have w820613 := w709757 (dvd_mul_right _ _) w991243
  have w095620 := nz (w709757 (a := ν) ⟨N * M * NF, by ring⟩ u1)
  have w271445 : j ≠ 0 := by rintro rfl; exact w526082 (dvd_zero l)
  obtain ⟨q, hq⟩ : ∃ q : w455416 T →+* ℂ, ∀ b ∈ w455416 T, val q b = val ev (val φ b) := ⟨ev.comp (φ.codRestrict _ w085608), fun b h => by
    rw [w273828 _ h, w273828 φ h, w273828 ev (w085608 _)]; rfl⟩
  have w199858 : ∀ (O : ValuationSubring ℂ), (∀ i, (y i : ℂ) ∈ O) → ∀ b : w455416 T, q b ∈ O := fun O h b => by
    rw [← v013988, hq _ b.2, v013988]
    exact w034976.1 (w606148 ev (w237514 ξ) (w085608 b) (w085608 b)) O fun i => hy i ▸ h i
  have w342685 : ∀ b : w455416 T, IsAlgebraic ℚ (q b) := fun b => IsIntegral.isAlgebraic ((w912447 (algebraMap ℚ ℂ)).2 fun O h => w199858 O (fun i =>
    (w912447 (algebraMap ℚ ℂ)).1 ((Algebra.IsIntegral.isIntegral (R := ℚ) (y i)).map k.val) O h) b)
  have w087246 : val q (T (.inl 0)) ^ (e * Nat.card Λ.G) = y I.z := by
    rw [hq _ (w237514 T _), ← hy, ← f1, w273828 φ (w237514 T _), v855644 ev (w085608 _)]
  have t0 : val q (T (.inl 0)) ≠ 0 := fun h => z0 (by rw [← w087246, h, zero_pow S.e0.ne'])
  have w358612 : ∀ ψ ∈ Ψ, val q (N * i ψ) = N * y (s ψ) := fun ψ h => by
    rw [hq _ (S.w327397 h), w207706 ψ h, v939105 ev (natCast_mem _ _) (w237514 ξ _), v009364, hy]
  have w817523 : ∀ z, val ev (ν * G.U false z) = ν * Λ.U I.c₀ (x false) z := fun z => by
    rw [v939105 ev (natCast_mem _ _) (mU z), v009364, gt]
  have w862949 : ∀ z, val q (ν * V z) = ν * Λ.w731930 g (Λ.U I.c₀ (x false)) z := fun z => by rw [hq _ (S.w888800 z).2, w816711]; exact w817523 _
  obtain ⟨W, hW⟩ := v202846 (w455416 T).subtype Subtype.val_injective q O (w199858 O w983405)
  have lt : ∀ b ∈ w455416 T, W.valuation b < 1 ↔ O.valuation (val q b) < 1 := fun b h => w273828 q h ▸ (hW ⟨b, h⟩).2
  have un : ∀ {r : ℕ}, O.valuation (r : ℂ) = 1 → W.valuation (r : L) = 1 := fun {r} h =>
    ((W.valuation_le_one_iff _).2 (natCast_mem W r)).eq_or_lt.resolve_right fun l =>
      (v009364 q r ▸ (lt _ (natCast_mem _ r)).1 l).ne h
  have hψ := (S.tow.2.2.2 L i).2 _ T (.inl 0) .inr O q W P _ S.bas Nat.card_pos (fun r => ⟨nofun, S.mon r⟩)
    (fun b => ⟨w199858 O w983405 b, hW b⟩) t0 ((pow_lt_one_iff_of_nonneg zero_le' S.e0.ne').1 (by
      rw [← map_pow, w087246, w569478]; exact pow_lt_one₀ zero_le' w641158 w271445)) w991243 fun ψ h => ⟨(w875373 ψ h).1, by
        rw [w358612 ψ h, map_mul, w820613, one_mul, (w875373 ψ h).2, ← w087246, map_pow, ← pow_mul]⟩
  have cyc := fun y z => S.v516095 (y := y) (z := z) pu (fun r => (hW ⟨_, w237514 T r⟩).1)
    (S.w420516 w723203 (fun O h ψ b => ⟨_, hψ O h ψ b⟩) fr (un u1)) (un w780697) fun z z' h => (top z z' h).imp fun Q h => h.imp fun μ h =>
      ⟨h.1, h.2.1, fun l => l.ne (by
        have := un h.2.2
        generalize (_ * _ : ℤ) = c at this ⊢
        obtain ⟨c, rfl | rfl⟩ := c.eq_nat_or_neg <;> simpa using this)⟩
  have fix : ∀ ι : L ≃ₐ[v436134 (up T (e * Nat.card Λ.G))] L, (∀ ψ ∈ Ψ, val q (ι (N * i ψ)) = val q (N * i ψ)) → ∀ ψ ∈ Ψ, ι (i ψ) = i ψ :=
    fun ι h => S.w649682 ι (S.w470091 ι (w521144 ι)) (val q · = 0) (fun b c d f h => by rw [v939105 q c f, h, zero_mul])
      (fun ψ b => (v701206 q (w332248 S.e0 ι _ (S.w327397 b)) (S.w327397 b)).trans (sub_eq_zero.2 (h ψ b))) fun ψ b => by
        rw [v939105 q (natCast_mem _ _) (S.w327397 b), v009364, w358612 ψ b]
        exact mul_ne_zero (nz w820613) (mul_ne_zero (nz w820613) (O.valuation.ne_zero_iff.1
          ((w875373 ψ b).2.trans_ne (pow_ne_zero _ (O.valuation.ne_zero_iff.2 z0)))))
  have w501155 : ∀ (ι : L ≃ₐ[v436134 (up T (e * Nat.card Λ.G))] L) γ h, (∀ z, ι (V z) = Λ.w731930 γ V z) →
      (∀ z, val q (ι (ν * V z)) = ν * Λ.w731930 (h * g) (Λ.U I.c₀ (x false)) z) → g * γ * g⁻¹ = h := fun ι γ h b c =>
    mul_inv_eq_iff_eq_mul.2 (Subtype.ext (Equiv.ext fun ω => w886124 Λ (loc.2 false).1 (loc.2 false).2.1 fun d =>
      mul_left_cancel₀ w095620 ((w862949 (d, γ.1 ω)).symm.trans (.trans (by rw [map_mul, map_natCast, b]; rfl) (c (d, ω))))))
  obtain ⟨σ, s1, s2, w624511⟩ := w050328 k O _ π _ l _ j lp S.e0 (y I.z).2 π.2 (fun h => by
    rw [h, map_zero, zero_pow w271445] at w569478; exact z0 (O.valuation.zero_iff.1 w569478)) w641158 w382937 w569478 w526082 w780697 w087246
  obtain ⟨ι₀, h₀⟩ := w391106 S.e0 S.bas q σ.toRingHom fun r => (f2 r).elim fun c h => by
    rw [hq _ (w112340 r), h, hy]; exact s2 _ (y c).2
  obtain ⟨γ₀, a₀⟩ := S.v089970 (ι₀ : L →+* L) (fix ι₀ fun ψ b => (h₀ _ (S.w327397 b)).symm.trans (by
    rw [w358612 ψ b]; exact s2 _ (mul_mem (natCast_mem k N) (y _).2)))
  have w395471 : σ ζ = ζ := loc.1 ▸ s2 _ (y _).2
  obtain ⟨w, mk⟩ := w606828 D C ζ S.hz σ I.c₀ _ (loc.2 false).1 _ (loc.2 false).1 (loc.2 false).2.1 w395471 fun c =>
    (loc.2 false).2.2 c ▸ s2 _ (y _).2
  obtain ⟨h, r1, r2⟩ := Λ.w670872 σ _ _ w w395471 mk
  have e₀ := w501155 ι₀ γ₀ h a₀ fun z => (h₀ _ (S.w888800 z).2).symm.trans (by
    rw [w862949, map_mul, map_natCast]; exact congrArg _ (r2 _ _ _))
  have m₀ : (ι₀, γ₀) ∈ S.H W := ⟨fun b c => (lt _ (sub_mem (w332248 S.e0 ι₀ b c) c)).2 (by
    rw [v701206 q (w332248 S.e0 ι₀ b c) c, ← h₀ b c, w273828 q c]; exact s1 _ (w342685 _) (w199858 O w983405 _)), a₀⟩
  obtain ⟨r, E, lE, hE⟩ := Nat.exists_eq_pow_mul_and_not_dvd S.e0.ne' l lp.ne_one
  have good : ∀ z ∈ S.H W, w145145 Λ (w293067 l v) (g * z.2 * g⁻¹) := fun z hz => by
    have w470490 := fun ι => w821451 (T := T) S.e0 (S.v874003 ι ▸ one_mem _)
    have one := ((v855644 q (w470490 z.1) _).symm.trans (congrArg _ (S.v874003 z.1))).trans (v511997 q)
    obtain ⟨c, hc⟩ := w624511 (val q (z.1 (T (.inl 0)) / T (.inl 0)) ^ E) r (by rw [pow_right_comm, one, one_pow])
      (by rw [← pow_mul, mul_comm E, ← hE, one])
    have : val q (ι₀ (T (.inl 0)) / T (.inl 0)) = σ (val q (T (.inl 0))) / val q (T (.inl 0)) := eq_div_of_mul_eq t0 (by
      rw [← v939105 q (w470490 ι₀) (w237514 T _), div_mul_cancel₀ _ (S.bas.1.ne_zero _)]; exact (h₀ _ (w237514 T _)).symm)
    have := cyc _ _ hz m₀ (k := E) (s := c) ((lt _ (sub_mem (pow_mem (w470490 _) _) (pow_mem (w470490 _) _))).2 (by
      rw [v701206 q (pow_mem (w470490 _) _) (pow_mem (w470490 _) _), v855644 q (w470490 _), v855644 q (w470490 _), hc, this, sub_self, map_zero]
      exact zero_lt_one))
    exact ⟨E, lE, by
      rw [← map_pow, conj_pow, this, ← conj_pow, e₀, map_pow, r1]
      exact (w681150 (w133764 σ _ w U N₀ v mk ad pr l lp.pos)).pow_left c⟩
  have := (w432652 S.e0 S.bas).isAlgebraic_field
  have := w581521.N.w196243 (K := v436134 (up T (e * Nat.card Λ.G))) (L := L)
  obtain ⟨B, hB⟩ := (⟨w491330 (K := v436134 (up T (e * Nat.card Λ.G))) V
    {f | ∃ γ, (∀ z, f z = Λ.w731930 γ V z) ∧ ¬ w145145 Λ (w293067 l v) (g * γ * g⁻¹)}ᶜ⟩ :
    IsClosed {ι : L ≃ₐ[v436134 (up T (e * Nat.card Λ.G))] L | ∃ γ, (∀ z, ι (V z) = Λ.w731930 γ V z) ∧ ¬ w145145 Λ (w293067 l v) (g * γ * g⁻¹)}).isCompact.elim_finite_subcover
    (fun b : w455416 T => {ι | ¬ W.valuation (ι b - b) < 1}) (fun b => w581521.N.w046667 b.1 {z | ¬ W.valuation (z - b) < 1})
    fun ι ⟨γ, b, c⟩ => by_contra fun d => c (good (ι, γ) ⟨fun z hz => not_not.1 fun f => d (Set.mem_iUnion.2 ⟨⟨z, hz⟩, f⟩), b⟩)
  refine ⟨B.image fun b => ⟨φ b, w085608 b⟩, fun τ γ b c d => by_contra fun w757149 => ?_⟩
  obtain ⟨ι, hι⟩ := w391106 S.e0 S.bas φ τ.toRingHom fun r => (f2 r).elim fun c h => h ▸ b c
  replace hι : ∀ z ∈ w455416 T, val φ (ι z) = τ (val φ z) := fun z h => (hι z h).symm
  obtain ⟨γ', a'⟩ := S.v089970 (ι : L →+* L) (fix ι fun ψ h => by
    rw [hq _ (w332248 S.e0 ι _ (S.w327397 h)), hq _ (S.w327397 h), hι _ (S.w327397 h), w207706 ψ h, map_mul, map_natCast, b])
  have e' := w501155 ι γ' γ a' fun z => by
    rw [hq _ (w332248 S.e0 ι _ (S.w888800 z).2), hι _ (S.w888800 z).2, w816711, map_mul, map_natCast, w046264.w731930, d]; exact w817523 _
  obtain ⟨z, hz, f⟩ := Set.mem_iUnion₂.1 (hB (a := ι) ⟨γ', a', e' ▸ w757149⟩)
  have w646542 := w332248 S.e0 ι _ z.2
  refine f ((lt _ (sub_mem w646542 z.2)).2 ?_)
  rw [hq _ (sub_mem w646542 z.2), v701206 φ w646542 z.2, hι _ z.2, v013988]
  exact c _ (Finset.mem_image_of_mem _ hz)

end w581521.H.w752667
