module

public import P.M16449
import P.M39996
import P.M87873
import P.M19127

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803

open w903466
namespace v232698
variable {R : w913560} (S : v232698 R)
private theorem w427138 (τ : S.v319415.v001272) (hm : 0 < τ.m) : 0 ≤ τ.𝔞 :=
  (mul_nonneg (τ.ok ⟨0, hm⟩).2.1.w457222.2 dist_nonneg).trans (τ.w197232 ⟨0, hm⟩)

private theorem w826745 (τ : S.v319415.v001272) : 0 ≤ τ.bound := by
  rcases τ.m.eq_zero_or_pos with hm | hm
  · simp [w678855.v001272.bound, hm]
  · exact mul_nonneg (by positivity) (S.w427138 τ hm)

private theorem w758381 (τ : S.v319415.v001272) :
    ∃ (g : w675311) (I : Fin τ.m → ℕ → Finset v642603) (n : Fin τ.m → S.w703009),
      (∀ i, Pairwise fun k k' => Disjoint (I k i) (I k' i)) ∧ ∀ k, S.w768461 (τ.u k) (n k) ∧
        S.v749107 (τ.u k) (n k) = τ.pt k ∧ ∀ i, ∀ ℓ ∈ v928440 (τ.u k i), ∀ h ∈ w006465 (w253013 (I k i)),
          (g i * h * (g i)⁻¹) • n k i ℓ = n k i ℓ := by
  obtain ⟨H, ⟨g, I, hI, hH⟩, fix⟩ := τ.fixed
  have one := fun k => S.w283330 (τ.ok k)
    (fun i => (w006465 (w253013 (I k i))).comap (MulAut.conj (g i)).symm.toMonoidHom) (τ.pt k) fun h hh =>
      fix k h (hH k ▸ fun i ω m hm => congrFun (hh i ω) ⟨m, hm⟩)
  choose n w236842 e fixed using one
  refine ⟨g, I, n, hI, fun k => ⟨w236842 k, e k, fun i ℓ hℓ h hh => fixed k i ℓ hℓ _ ?_⟩⟩
  simpa [Subgroup.mem_comap, mul_assoc] using hh

theorem w587409 (τ : S.v319415.v001272) : ∃ ν : ℕ → v746865.v001272 S.A,
    (∀ i, ∀ ℓ ∈ (ν i).supp, ∃ k, (ℓ : ℕ) ∣ τ.u k i) ∧
    (∀ (x : S.X) y, S.v208099 y x.1 → Tendsto (fun i => S.d.w664959 (ν i) (y i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.ht y - τ.w464261 x))) ∧
    ∀ (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ) (c ε : ℝ), 0 < ε → (∀ᶠ i in (R.U : Filter ℕ), S.A.w152852 (y i) ∧
      w904492.w327685 (y i) (ρ i) ∧ (ρ i : ℝ) ≤ R.J i ^ (1 / 2 : ℝ) ∧ w903466.w225675 (y i).w219048 ≤ c * S.lam i) →
      ∀ᶠ i in (R.U : Filter ℕ), -S.d.w664959 (ν i) (y i) ≤ (τ.bound * c + ε) * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  rcases τ.m.eq_zero_or_pos with hm | hm
  ·
    have : IsEmpty (Fin τ.m) := hm ▸ inferInstanceAs (IsEmpty (Fin 0))
    refine ⟨fun _ => .triv S.A, fun i ℓ h => absurd h (Finset.notMem_empty ℓ), fun x y hy => ?_,
      fun y ρ c ε hε hy => ?_⟩
    · simpa [v622112.w115126, w678855.v001272.w464261] using (w668408.w809363 hy.1).1
    · filter_upwards [hy, S.w627796] with i hi pos
      simp only [v622112.w115126, w678855.v001272.bound, hm]
      have := S.d.w285291 hi.1
      have := mul_pos hε pos
      norm_num
      linarith
  obtain ⟨g, I, n, hI, hn⟩ := S.w758381 τ
  choose ν w683382 mem w715738 sum using fun i =>
    w088337 hm (fun k => τ.u k i) (fun k => n k i) fun k => (hn k).1.1 i
  refine ⟨ν, fun i ℓ h => ⟨_, Nat.dvd_of_mem_primeFactors (v728558.1 (mem i ℓ h))⟩, fun x y hy => ?_,
    fun y ρ c ε hε hy => ?_⟩
  · have w073250 : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun k k' => Nat.Coprime (τ.u k i) (τ.u k' i) := by
      simp only [Pairwise, eventually_all]
      exact fun k k' h => τ.w821279 h
    have lim := (w668408.w809363 hy.1).1.sub
      (tendsto_finsetSum Finset.univ fun k _ => S.w010153 (τ.ok k) hy (hn k).1)
    simp only [fun k => (hn k).2.1] at lim
    refine lim.congr' ?_
    filter_upwards [w073250] with i hi
    rw [v622112.w664959, sum i hi fun ℓ p => Real.log ℓ * (S.A.pl ℓ).b (y i) p, sub_div, Finset.sum_div]
  ·
    obtain ⟨a, close, ha⟩ : ∃ a, 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * a * c < τ.bound * c + ε / 2 ∧ τ.𝔞 < a := by
      have cont : ContinuousAt (fun a => 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * a * c) τ.𝔞 := by fun_prop
      exact (((cont.eventually_lt_const (lt_add_of_pos_right _ (half_pos hε))).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi τ.𝔞))).exists
    have a0 : 0 ≤ a := (S.w427138 τ hm).trans ha.le
    have size := eventually_all.2 fun k => S.w044953 (τ.ok k) (hn k).1 (a := a)
      ((hn k).2.1 ▸ (τ.w197232 k).trans_lt ha)
    filter_upwards [hy, size, S.w506348, S.w321100 (C := S.c₀ * (τ.m : ℝ) ^ (3 / 2 : ℝ)) (B := τ.m)
      (mul_nonneg S.hA.nonneg (by positivity)) (Nat.cast_nonneg _) a0 (half_pos hε)]
      with i ⟨fin, int, hρ, hc⟩ size ⟨hl, w513829, _⟩ err
    have w833695 := S.hA.w965551 τ.m (fun k => I k i) (g i) (ν i) (w683382 i) (a * (S.lam i * R.J i)) (hI i)
      (fun ℓ hℓ h hh => w715738 i ℓ ▸ (hn _).2.2 i ℓ (mem i ℓ hℓ) h hh) (fun k => le_trans ?_ (size k)) _ _ fin int
    · have main := mul_le_mul_of_nonneg_left hc
        (show 0 ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * (a * (S.lam i * R.J i)) by positivity)
      have := mul_le_mul_of_nonneg_right close.le (show 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i by positivity)
      linarith [err _ (Nat.cast_nonneg _) hρ]
    · rw [Finset.sum_congr rfl fun ℓ hℓ => by rw [w715738 i ℓ, (Finset.mem_filter.1 hℓ).2]]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ => ?_) fun ℓ _ _ =>
        mul_nonneg dist_nonneg (Real.log_natCast_nonneg _)
      exact (Finset.mem_filter.1 hℓ).2 ▸ mem i ℓ (Finset.mem_filter.1 hℓ).1

theorem w833695 (τ : S.v319415.v001272) (x : S.X) : -S.D x + τ.w464261 x ≤ τ.bound * w225675 x := by
  obtain ⟨ν, -, lim, bound⟩ := S.w587409 τ
  obtain ⟨y, hy, least⟩ := S.w279149 x
  obtain ⟨ρ, int, hρ⟩ := hy.1.range
  obtain ⟨K, hK⟩ := hρ.bound
  have range : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ R.J i ^ (1 / 2 : ℝ) := by
    filter_upwards [hK, R.w953660 K (s := 1 / 10) (t := 1 / 2) (by norm_num) one_pos, S.w506348] with i h₁ h₂ h
    rw [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h.2.1) _)] at h₁
    linarith
  have le : ∀ ε > 0, -(S.ht y - τ.w464261 x) ≤ τ.bound * (w225675 x + ε) + ε := fun ε hε => by
    have norm := S.w877372 hy.w795797.2.1 (lt_add_of_pos_right _ hε)
    refine le_of_tendsto (lim x y hy).neg ?_
    filter_upwards [bound y ρ (w225675 x + ε) ε hε ((range.and norm).mono fun i h => ⟨hy.1.fin i, int i, h⟩),
      S.w627796] with i hi pos
    rwa [← neg_div, div_le_iff₀ pos]
  have cont : ContinuousAt (fun ε => τ.bound * (w225675 x + ε) + ε) 0 := by fun_prop
  have := ge_of_tendsto (cont.tendsto.mono_left nhdsWithin_le_nhds) 
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) le)
  rw [least] at this
  linarith

private theorem w973237 {a c : ℕ → ℕ} (hc : R.v860484 (w220534 c)) (h : ∀ i, a i ≤ c i) : R.v860484 (w220534 a) := by
  obtain ⟨C, hC⟩ := hc
  refine ⟨C, hC.mono fun i hi => le_trans ?_ hi⟩
  simpa using h i

theorem v463399 {a b c : ℕ → ℕ} (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i))
    (hc : R.v860484 (w220534 c)) : ∀ (τ : S.v319415.v001272) (A₀ A₁ : ℝ≥0) (z₀ z₁ w174531 y : S.X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ S.v832321 A₀ → z₁ ∈ S.v832321 A₀ → w174531 ∈ S.v832321 A₀ → y ∈ S.v832321 A₁ →
    -S.D y + τ.w464261 y + S.w118274 a y z₀ + S.w118274 b y z₁ + S.w118274 c y w174531 + S.w992900 a c y z₀ ≤
      (v921748.fin c).depth R * (w225675 y * (S.w744042 z₀ z₁ w174531 + w225675 y) + 9 * A₁ ^ 2) +
      ((S.D z₀ - τ.w464261 z₀) + (S.D z₁ - τ.w464261 z₁) + (S.D w174531 - τ.w464261 w174531)) + 2 * (3 * A₀ + A₁) * τ.bound := by
  intro τ A₀ A₁ z₀ z₁ w174531 y w073250 b₀ b₁ bi w739879
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  have hbc : ∀ i, b i ≤ c i := fun i => (h i).2.2.1 ▸ Nat.le_add_left _ _
  obtain ⟨ν, supp, lim, bound⟩ := S.w587409 τ
  obtain ⟨x₀, r₀, e₀, i₀⟩ := S.w761981 b₀
  obtain ⟨x₁, r₁, e₁, i₁⟩ := S.w761981 b₁
  obtain ⟨w596062, w344810, w070244, ii⟩ := S.w761981 bi
  obtain ⟨w, rw, w784294, w507647⟩ := S.w761981 w739879
  set ρ₀ : ℕ → ℕ := fun i => max 1 ⌈(A₀ : ℝ) * S.lam i⌉₊
  set ρ₁ : ℕ → ℕ := fun i => max 1 ⌈(A₁ : ℝ) * S.lam i⌉₊
  have l₀ : Tendsto (fun i => (ρ₀ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 A₀) := S.w605332 A₀
  have l₁ : Tendsto (fun i => (ρ₁ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 A₁) := S.w605332 A₁
  have int : ∀ i v, w904492.w327685 (![x₀ i, x₁ i, w596062 i, w i] v) (![ρ₀ i, ρ₀ i, ρ₀ i, ρ₁ i] v) := fun i v => by
    fin_cases v
    exacts [(i₀ i).mono (le_max_right _ _), (i₁ i).mono (le_max_right _ _), (ii i).mono (le_max_right _ _),
      (w507647 i).mono (le_max_right _ _)]
  have fin : ∀ i v, S.A.w152852 (![x₀ i, x₁ i, w596062 i, w i] v) := fun i v => by
    fin_cases v
    exacts [r₀.1.fin i, r₁.1.fin i, w344810.1.fin i, rw.1.fin i]
  choose h' w861866 w318804 w805804 w011199 using fun i =>
    w913724 S.hA.w621439 (h i) (le_max_left _ _) (le_max_left _ _) (fin i) (int i) (ν i)
  have off : ∀ᶠ i in (R.U : Filter ℕ), ∀ ℓ ∈ (ν i).supp, ¬ (ℓ : ℕ) ∣ a i * b i * c i * (a i + c i) := by
    filter_upwards [eventually_all.2 w073250] with i hi ℓ hℓ hd
    obtain ⟨k, hk⟩ := supp i ℓ hℓ
    exact ℓ.2.ne_one (Nat.eq_one_of_dvd_coprimes (hi k) hk hd)
  have real := S.w608618 hac hc (ρ := ρ₁) (ρ' := ρ₀) (e := A₀ + A₁ + 1) rw r₀ (by
    filter_upwards [S.w877372 l₁ (c' := A₀ + A₁ + 1) (by linarith [A₀.coe_nonneg]),
      S.w877372 l₀ (c' := A₀ + A₁ + 1) (by linarith [A₁.coe_nonneg])] with i h₁ h₀
    exact ⟨int i 3, int i 0, h₁, h₀⟩)
  have left := ((((lim y w rw).neg.add (S.w495121 (w973237 hc fun i => (hac i).2) rw r₀)).add
    (S.w495121 (w973237 hc hbc) rw r₁)).add (S.w495121 hc rw w344810)).add real
  have right := (hc.w457222.1.mul ((rw.w795797.2.1.mul ((S.w707216 r₀ r₁ w344810).add rw.w795797.1)).add
    ((l₁.pow 2).const_mul 9))).add (((lim z₀ x₀ r₀).add (lim z₁ x₁ r₁)).add (lim w174531 w596062 w344810))
  rw [e₀, e₁, w070244] at right
  rw [w784294] at left
  have total : Tendsto (fun i => ((3 * ρ₀ i + ρ₁ i : ℕ) : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 (3 * A₀ + A₁)) :=
    ((l₀.const_mul 3).add l₁).congr fun i => by push_cast; ring
  have le := fun ε (hε : 0 < ε) => le_of_tendsto (b := τ.bound * (3 * A₀ + A₁ + ε) + ε + ε) (left.sub right) (by
    have range := S.w877372 total (lt_add_of_pos_right _ hε)
    have w833695 := bound h' (fun i => 3 * ρ₀ i + ρ₁ i) (3 * A₀ + A₁ + ε) ε hε (by
      filter_upwards [range, S.w506348,
        R.w953660 (3 * A₀ + A₁ + ε) (s := 1 / 20) (t := 1 / 2) (by norm_num) one_pos] with i hi ⟨_, _, hl⟩ w513829
      have := mul_le_mul_of_nonneg_left hl (show 0 ≤ 3 * (A₀ : ℝ) + A₁ + ε by positivity)
      exact ⟨w861866 i, w318804 i, by linarith, (w805804 i).trans hi⟩)
    filter_upwards [w833695, off, range, S.w633177 (e := 3 * A₀ + A₁ + ε) S.hA.nonneg hε, S.w506348]
      with i w833695 off range err ⟨hl, w513829, _⟩
    have := w011199 i off
    have := err _ (Nat.cast_nonneg _) range
    rw [← mul_le_mul_iff_left₀ (show 0 < (S.lam i : ℝ) ^ 2 * R.J i by positivity)]
    simp only [w881442]
    field_simp
    linarith)
  have cont : ContinuousAt (fun ε => τ.bound * (3 * A₀ + A₁ + ε) + ε + ε) 0 := by fun_prop
  have := ge_of_tendsto (cont.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) le)
  have := mul_nonneg (S.w826745 τ) (show 0 ≤ 3 * (A₀ : ℝ) + A₁ by positivity)
  change _ ≤ R.v115716 (fun i => Real.log (c i)) * (w903466.w225675 y.1 * (_ + w903466.w225675 y.1) + _) + _ + _
  linarith

end v232698

end w357961.w075803
