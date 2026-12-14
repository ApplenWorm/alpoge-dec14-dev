import P.M73946
import P.M39573

set_option autoImplicit false
noncomputable section
namespace w581521.H.w752667
section
open MvPolynomial w581521.H.w068517 w581521.H.w638885 w581521.w063846 w810138.w250134
open w810138.F (v343061)
variable {D : w063846} {C : D.v410370} {ζ : ℂ} {m m' l Y n : ℕ} {K L F : Type} [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]
  [Field F] [CharZero F] [IsAlgClosed F] {Λ : w046264 C ζ m l Y} {I : v167553 C m'} {p : w295602 D.n ℝ} {Ψ w280407 : Finset K} {t : Fin n → K}
  {N e M ν : ℕ} {a : K → ℕ} {i : K →+* L} {J : L →+* ℂ} {T : Fin 1 ⊕ Fin n → L} {u : Option (Fin (C.r 3)) → L} {V : Λ.A → L}
  {s : K → Fin m'} {s' : Fin n → Fin m'} {b : Option (Fin (C.r 3)) → K}

theorem v568754.w382937 (S : v568754 Λ I.c₀ p Ψ t N e M ν a i J T u V) (w606828 : w334258) (w050328 : w193571) (pu : w952300) (w723203 : w581521.N.w632331)
    {x} {k : w870640} [NumberField k] {y : Fin m' → k} {v} {P NF j : ℕ} (loc : w588642 I ζ x fun i => y i)
    (w133764 : w175273.w661643 C (x false) v) (lp : l.Prime) (z0 : (y I.z : ℂ) ≠ 0) {O : ValuationSubring ℂ} (w983405 : ∀ i, (y i : ℂ) ∈ O)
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
      exact (w681150 (w133764 σ w mk l lp.pos)).pow_left c⟩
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
end
open MvPolynomial w810138.w250134.w036596 w581521.H.w933133 w581521.H.w068517 w581521.H.w638885 w581521.w063846
open w810138.w250134 hiding w497977
open w810138.F (v343061)

theorem w427383 {k : w870640} {O O' : ValuationSubring ℂ} (h : O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ)) {N : ℕ}
    (e : O.valuation (N : ℂ) = 1) : O'.valuation (N : ℂ) = 1 := by
  have := (w810138.w557246.v930350 O (algebraMap k ℂ) (N : k) 1).2 (by simpa using e)
  rw [← h, w810138.w557246.v930350] at this
  simpa using this

open Classical in
theorem _root_.w175273.R.w973498 (w606828 : w334258) (hm : w273445) (free : w021657) (w050328 : w193571) (pu : w952300) (w723203 : w581521.N.w632331) : w175273.R.w001338 := by
  intro D C ζ hz m₀ n N e M K _ _ _ j Ψ t b c₀ p hp w314287 e0 M0 p0 ht
  generalize hΨ : insert (0 : K) Ψ = w280407
  intro hb
  have h0 : Ψ ⊆ w280407 := hΨ ▸ @Finset.subset_insert _ (_) _ _
  have h1 : ∀ o, b o = 0 ∨ b o ∈ Ψ := fun o => (@Finset.mem_insert _ (_) _ _ _).1 (hΨ ▸ (hb o).1)
  by_cases hψ : ∀ ψ ∈ Ψ, N * ψ ∈ w455416 t
  swap
  · exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ tow => (hψ tow.2.2.1).elim⟩
  obtain ⟨q, c1, hq, eq⟩ := w354424 (T := t) (a := fun c => N * b (some c)) fun c =>
    (h1 _).elim (fun h => by rw [h, mul_zero]; exact zero_mem _) (hψ _)
  obtain ⟨𝓖, w890175⟩ := IsNoetherian.noetherian (RingHom.ker (w059768 (Subtype.val : w280407 → K)))
  choose sz w240261 using w472603 (τ := w280407)
  obtain ⟨w915672, fr⟩ := free D C ζ hz m₀
  have x1 := (w036596.w497977.const e).mul w036596.w497977.v011996
  have w838305 := x1.mul w036596.w497977.v011996
  have w223984 := (w838305.add w036596.w497977.v011996).add (w036596.w497977.const (c1 + N * M + 1))
  have w617143 := ((w628414 (w628414 w223984)).add (w036596.w497977.const 1)).add (w831684 2 ((w831684 (Fintype.card (Fin (C.r 3)))
    ((w036596.w497977.const (n ^ n)).mul w223984)).mul w223984))
  have w862646 := (w036596.w497977.const m₀).mul w036596.w497977.v011996
  obtain ⟨w905775, h4⟩ := (((w036596.w497977.const (N * M)).add (w831684 w915672 w036596.w497977.v011996)).add (x1.add (w838305.mul w838305))).add
    ((w862646.mul w862646).mul (((w617143.mul w617143).mul (w617143.mul w617143)).add ((w617143.add (w036596.w497977.const 1)).mul w617143)))
  refine ⟨w905775 + 𝓖.sup sz + M + 3, fun a m I s s' x k _ y P 𝒬 tow hI ht' loc w593578 z0 r1 r2 w080042 hQ =>
    ⟨fun O h => ?_, fun l Y Λ lp Pl w916073 => ?_⟩⟩
  · obtain ⟨c, -, π, i, i0, -, d, -, f⟩ := hQ O h
    exact ⟨c, (w810138.w557246.w559312 O (algebraMap k ℂ) _).1 (f ▸ pow_lt_one₀ zero_le' d i0.ne')⟩
  by_cases ha : ∀ ψ ∈ Ψ, a ψ < P
  swap
  · exact ⟨1, one_pos, Nat.one_le_two_pow, fun _ _ => ⟨0, fun O _ h => (ha fun ψ b => ((hQ O h).2.1 ψ b).1).elim⟩⟩
  subst hI
  replace h4 := h4 (P + Y) (by omega)
  dsimp only at h4
  obtain ⟨L, _, _, _, i, J, T, hT, w513829, mon, tr⟩ := w667821 ht j fun r => e * Nat.card Λ.G * a (t r)
  have w229605 : (M : L) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have hu : ∀ o, M * (i (b o) / M) = i (b o) := fun o => mul_div_cancel₀ _ w229605
  have ju : ∀ o, J (i (b o) / M) = w872534 C ζ I.c₀ p o := fun o => by
    rw [map_div₀, w513829, (hb o).2, map_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 M0.ne')]
  obtain ⟨q', V, hq', hV⟩ := w560058 Λ hp p0 J fun c => ju (some c)
  have w315688 : Nat.card Λ.G ≤ P + Y := Λ.card.2.trans (Nat.le_add_left _ _)
  have w417174 : ∀ {c}, c ≤ P → e * Nat.card Λ.G * c ≤ e * (P + Y) * (P + Y) := fun h =>
    Nat.mul_le_mul (Nat.mul_le_mul_left e w315688) (h.trans (Nat.le_add_right _ _))
  obtain ⟨R, w773159, w126696⟩ := w245160 hT (t := fun r => i (t r)) (Y := e * (P + Y) * (P + Y) + (P + Y) + (c1 + N * M + 1))
    (w259692 hq' (by omega)) (w259692 hq (by omega)) (mul_pos w314287 M0) (w579304 Nat.lt_two_pow_self.le (by omega)) (fun r => by
      rw [mon]
      exact ⟨(((w357067.v910903 _).pow _).mul (w357067.v910903 _)).mono (by have := w417174 (ha _ (tow.2.1 r)).le; omega) (by simpa using w755410 _),
        mul_mem (pow_mem (w176578 T _) _) (w176578 T _)⟩) (u := fun c => i (b (some c)) / M) fun c => by
      rw [Nat.cast_mul, mul_assoc, hu, ← map_natCast i, ← map_mul,
        show w059768 (fun r => i (t r)) = i.comp (w059768 t) from RingHom.ext fun f => (w214489 i t f).symm, ← Polynomial.hom_eval₂, eq, map_zero]
  generalize e * (P + Y) * (P + Y) + (P + Y) + (c1 + N * M + 1) = Y' at h4 w773159 w126696
  generalize w512847 : w022064 (w022064 Y') + 1 + ((n ^ n * Y') ^ Fintype.card (Fin (C.r 3)) * Y') ^ 2 = Z at h4
  rw [← Nat.cast_pow] at w126696
  have S : v568754 Λ I.c₀ p Ψ t N e M ((N * M) ^ w022064 Y') a i J T (fun o => i (b o) / M) V := ⟨hm, hz, hp, p0, tow, hT, mon, M0,
    mul_pos e0 Nat.card_pos, fun o => ⟨ju o, (h1 o).imp (fun h => by rw [h, map_zero, zero_div]) fun h => ⟨_, h, hu o⟩⟩,
    fun z => ⟨(hV z).1, (w126696 _ (hV z).2).1⟩⟩
  have key : ∀ z : Λ.A × Λ.A, ∃ N' : ℕ, 0 < N' ∧ N' ≤ 2 ^ (Z * Z * (Z * Z) + (Z + 1) * Z) ∧ (V z.1 ≠ V z.2 →
      ∃ (Q : Polynomial (MvPolynomial _ ℤ)) (μ : _ →₀ ℕ), Q.eval₂ (w059768 T) (((N * M) ^ w022064 Y' : ℕ) * (V z.1 - V z.2)) = 0 ∧
        μ.degree = (Q.coeff 0).totalDegree ∧ N' = ((∏ i, (μ i).factorial : ℕ) * (Q.coeff 0).coeff μ).natAbs) := fun z => by
    by_cases h : V z.1 = V z.2
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun a => (a h).elim⟩
    have := (w126696 _ (hV z.1).2).2 _ (hV z.2).2
    obtain ⟨Q, μ, N', a1, a2, a3, w560602, w531508⟩ := w265006 hT (Z := Z) (mul_ne_zero (Nat.cast_ne_zero.2 (pow_pos (mul_pos w314287 M0) _).ne')
      (sub_ne_zero.2 h)) (w663026 this.1 (by omega)) ((w723964 hT this.2).trans (by omega))
    exact ⟨N', w560602, w531508, fun _ => ⟨Q, μ, a1, a2, a3⟩⟩
  choose N' n0 n1 w570428 using key
  obtain ⟨NF, w085608, f1, f2⟩ := fr l Y Λ w916073
  have kX := Nat.mul_le_mul_left m₀ (Λ.card.1.trans (Nat.le_add_left Y P))
  refine ⟨N * M * NF * (e * Nat.card Λ.G * (e * Nat.card Λ.G * P).factorial) * ∏ z, N' z,
    mul_pos (mul_pos (mul_pos (mul_pos w314287 M0) w085608) (mul_pos S.e0 (Nat.factorial_pos _))) (Finset.prod_pos fun z _ => n0 z),
    w579304 (w954770 (w954770 (w954770 Nat.lt_two_pow_self.le (w579304 f1 (Nat.pow_le_pow_left (Nat.le_add_left Y P) w915672)))
      (w954770 (w579304 Nat.lt_two_pow_self.le (Nat.mul_le_mul_left e w315688)) (w076878 (w417174 le_rfl))))
      (w579304 (w572199 n1) (Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul kX kX))))
      (h4.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun v w133764 => ⟨0, fun w848696 O h _ nd hO => ?_⟩⟩
  obtain ⟨w187560, w850106, π, j', w271445, w372653, w392929, w705478, w231367⟩ := hQ w848696 h
  rw [← hO] at w187560 w850106 w392929 w705478 w231367
  rw [Bool.eq_false_iff.2 ht']
  intro F _ _ _ ξ G ev ok gt hy w942729
  replace w942729 : ∀ f, v071449 f P → aeval y f = 0 → aeval ξ f = 0 := fun f a c =>
    w942729 f a ((w214489 (algebraMap k ℂ) y f).symm.trans (by rw [c, map_zero]))
  have u := w427383 hO nd
  have w026888 := w709757 (dvd_mul_right _ _) u
  have ub := w709757 (dvd_mul_right _ _) w026888
  have w916319 := w709757 (dvd_mul_left _ _) w026888
  have w141970 := w709757 (dvd_mul_right _ _) ub
  have w617143 : (y I.z : ℂ) ≠ 0 := fun h => z0 (Subtype.ext h)
  have w857491 : ∀ {c d : k} {r : ℕ}, (O.comap (algebraMap k ℂ)).valuation c = (O.comap (algebraMap k ℂ)).valuation d ^ r →
      O.valuation c = O.valuation d ^ r := fun h => by
    rw [← map_pow, w810138.w557246.v930350, map_pow, map_pow] at h; exact h
  have w456038 : ∀ f : MvPolynomial w280407 ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => ξ (s ψ.1)) f = 0 :=
    (fun f hf => (Ideal.span_le (I := RingHom.ker (w059768 fun ψ : w280407 => ξ (s ψ)))).2 (fun f hf => (aeval_rename _ _ _).symm.trans
      (w942729 (rename (fun ψ : w280407 => s ψ) f) (fun t ρ a c => aeval_rename (fun ψ : w280407 => s ψ) t f ▸ w172116 (w240261 f)
        ((Finset.le_sup hf).trans (by omega)) _ ρ a fun _ => c _) ((aeval_rename _ _ _).trans (r1 f (w890175.le (Ideal.subset_span hf))))))
      (w890175.ge hf))
  have w475049 : ∀ o, ξ (s (b o)) = M * ξ (o.elim I.ζ (I.u false)) := (fun o => by
      simpa [sub_eq_zero] using w942729 _ (w172116 (w789778 (w172116 (w913296 (s (b o))) (Nat.le_add_left 1 M)) (w234773
        (w587355 (n := M) Nat.lt_two_pow_self.le) (w913296 (o.elim I.ζ (I.u false))))) (by omega)) (by simp [r2]))
  have w303567 : ∀ r, ξ (s (t r)) = ξ I.z ^ a (t r) * ξ (s' r) := fun r => by
      simpa [sub_eq_zero] using w942729 _ ((((w418758.X (s (t r))).mono (by omega) le_rfl).v121055 ((((w418758.X I.z).pow (a (t r))).mul
        (w418758.X (s' r))).mono (by have := ha _ (tow.2.1 r); omega) (B' := 1) (by simp))).mono le_rfl
        (by simpa [one_add_one_eq_two] using v847862 (a := 1) (b := P) (by omega))) (by simp [w080042])
  have w824431 : ∀ z, V z ∈ w455416 fun o => i (b o) / M := fun z => w880779 (.id L)
    (fun c => w237514 (fun o => i (b o) / M) (some c)) (w925199.2 ⟨q', hq'.1, (hV z).2⟩)
  have w353047 : ξ I.z ≠ 0 := fun h => w617143 ((hy _).symm.trans (by rw [h, v767216]))
  obtain ⟨φ, g, w586492, g1, g2, w731638, w969539⟩ := S.v749107 tr h0 (fun o => ⟨(hb o).1, hu o⟩) w824431 G ok w353047 w456038 w475049 w303567
  obtain ⟨q'', V', hq'', hV'⟩ := w560058 Λ (ok.1.2 false).1 (ok.1.2 false).2.1 G.j (ok.1.2 false).2.2
  refine S.w382937 w606828 w050328 pu w723203 loc w133764 lp w617143 w187560 (fun ψ h => ⟨(w850106 ψ h).1.le, w857491 (w850106 ψ h).2⟩) ((w810138.w557246.w559312 O _ _).1 w392929)
    (fun z h c => (w810138.w557246.w042375 O _ _ _).1 (w705478 ⟨z, h⟩ ((w810138.w557246.w559312 O _ _).2 c))) (w857491 w231367)
    (Nat.not_dvd_of_pos_of_lt w271445 (by omega)) (fun O => f2 p hp _ O p0) ?_ (w709757 (dvd_mul_right _ _) w916319) ?_
    (fun z z' h => ?_) G ev gt hy (fun z => ?_) φ g w586492 g1 g2 w731638 w969539
  · rw [mul_right_comm, Nat.cast_mul, map_mul, ub, Nat.cast_pow, map_pow, w141970, one_pow, one_mul]
  · rw [Nat.cast_mul, map_mul, w709757 (dvd_mul_right _ _) w141970, w709757 (dvd_mul_left _ _) w916319, one_mul]
  · obtain ⟨Q, μ, a1, a2, a3⟩ := w570428 (z, z') h
    exact ⟨Q, μ, a1, a2, a3 ▸ w709757 ((Finset.dvd_prod_of_mem N' (Finset.mem_univ (z, z'))).mul_left _) u⟩
  · rw [← G.j.injective ((hV' z).1.trans (ok.2 false z).symm)]
    exact w880779 (.id F) (fun c => w237514 ξ _) (w925199.2 ⟨q'', hq''.1, (hV' z).2⟩)

end w581521.H.w752667
