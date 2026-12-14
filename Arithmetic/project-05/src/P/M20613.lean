module

public import P.M64247
public import P.M76010
import P.M41742

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace w357961
namespace w904492
namespace w327440
open v747052.Sub w322504 w042289
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w540075 (p q : K[X]) (e e' : ℕ) : w165934 (p + q) e e' = w165934 p e e' + w165934 q e e' := by
  ext i j
  simp [w165934, add_mul]

theorem w203071 (c : K) (p : K[X]) (e e' : ℕ) : w165934 (C c * p) e e' = c • w165934 p e e' := by
  ext i j
  simp [w165934, mul_assoc]

theorem w858802 (p : K × K) {d j : ℕ} (h : j ≤ d) : w175413.val p d (X ^ j) = p.1 ^ j * p.2 ^ (d - j) := by
  rw [w175413.w772498, Finset.sum_eq_single ⟨j, by omega⟩ (fun i _ hi => ?_) (by simp)]
  · simp
  · rw [coeff_X_pow, ite_eq_right fun h' => hi (Fin.ext h'), mul_zero]

theorem w591810 (p : K × K) {q : K[X]} {m e e' : ℕ} (hq : q.natDegree ≤ m) (he : e' = e + m) :
    w781849 p e' * w165934 q e e' = w175413.val p m q • w781849 p e := by
  ext u j
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by have := j.2; omega⟩
  obtain rfl : e' = m + d + 1 := by omega
  have hj : (j : ℕ) ≤ d := Nat.lt_succ_iff.1 j.2
  have h := w175413.v939105 p hq ((natDegree_X_pow_le (j : ℕ)).trans hj)
  rw [w175413.w772498, w858802 p hj] at h
  exact h

theorem w620798 {p : K × K} (hp : p ≠ 0) (m : ℕ) : ∃ j ≤ m, w175413.val p m (X ^ j) ≠ 0 := by
  by_cases h : p.1 = 0
  · refine ⟨0, m.zero_le, ?_⟩
    rw [w858802 p m.zero_le, pow_zero, one_mul]
    exact pow_ne_zero _ fun h₂ => hp (Prod.ext h h₂)
  · exact ⟨m, le_rfl, by simp [w858802 p le_rfl, h]⟩

theorem w616728 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {n : ℕ} {p : K[X]}
    (hp : p.natDegree ≤ n + 1) :
    ∃ (u : K[X]) (c : K), u.natDegree ≤ n ∧ p = w881701 g 0 * u + C c * w881701 g 1 ^ (n + 1) := by
  obtain ⟨y, hy⟩ := w175413.w024960 hg (w175413.v325187 (n + 2) p)
  rw [w175413.w335132] at hy
  have deg : p.degree < (n + 2 : ℕ) := degree_le_natDegree.trans_lt (Nat.cast_lt.2 (by omega))
  refine ⟨_, y 0, natDegree_le_iff_degree_le.2
    (Order.le_of_lt_succ (w175413.w346564 g fun j : Fin (n + 1) => y j.succ)), ?_⟩
  rw [w175413.w139590 deg (w175413.w346564 g y) hy, Fin.sum_univ_succ, add_comm, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_succ, show n + 2 - 1 - (j + 1) = n + 1 - 1 - j by omega]
    ring
  · simp

theorem w680078 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q m : ℕ) :
    v663963 (w194193 g q (m + q)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (w165934 (w881701 g 0 ^ q) m (m + q)) := by
  refine w830202 ?_ fun x hx => ?_
  · ext i j
    exact congrFun (w175413.w983590 hg q (w175413.w600344 j)) i
  · obtain ⟨f, hf, rfl⟩ := w175413.w824963 x
    obtain ⟨u, hu, rfl⟩ := w175413.w871312 hg hf hx
    exact ⟨_, w175413.w414260 _ hu _⟩

section w731238
variable {𝒰 : Set (M.Sub Unit)} {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι}

theorem w259242 (h : ∀ j, v747052.v968609 𝒰 ι (A j)) : v747052.v968609 𝒰 ι (⨅ j, A j : M.Sub ι) :=
  Finset.inf_univ_eq_iInf A ▸ v747052.v968609.v592613 _ fun j _ => h j

theorem w359045 (h : ∀ j, v747052.v968609 𝒰 ι (A j)) : v747052.v968609 𝒰 ι (⨆ j, A j : M.Sub ι) :=
  Finset.sup_univ_eq_iSup A ▸ v747052.v968609.v109439 _ fun j _ => h j
end w731238

variable {e e' e'' : ℕ}

def v814383 (A : M.Sub (Fin e)) (e' : ℕ) : M.Sub (Fin e') :=
  ⨆ i : Fin (e' - e + 1), A.map (w165934 (X ^ (i : ℕ)) e e')

variable {A : M.Sub (Fin e)}

theorem v011502 (he : e ≤ e') {B : M.Sub (Fin e')}
    (h : ∀ i, i + e ≤ e' → A.map (w165934 (X ^ i) e e') ≤ B) : v814383 A e' ≤ B :=
  iSup_le fun i => h i (by have := i.2; omega)

theorem w982685 {p : K[X]} (hp : p.natDegree + e ≤ e') : A.map (w165934 p e e') ≤ v814383 A e' := by
  have sum : w165934 p e e' = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • w165934 (X ^ i) e e' := by
    ext i j
    conv_lhs => rw [w165934, p.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp only [Matrix.sum_apply, Matrix.smul_apply, w165934, mul_assoc, coeff_C_mul, smul_eq_mul]
  rw [sum]
  refine v138734 _ _ fun i hi => (w605169 _ _ _).trans ?_
  exact le_iSup_of_le (α := M.Sub _) ⟨i, by have := Finset.mem_range.1 hi; omega⟩ le_rfl

theorem w517660 (A : M.Sub (Fin e)) : v814383 A e = A := by
  refine le_antisymm (v011502 le_rfl fun i hi => ?_) ?_
  · rw [show i = 0 by omega, pow_zero, w672041, v747052.Sub.v117787]
  · simpa [w672041] using w982685 (A := A) (p := 1) (e' := e) (by simp)

theorem w902203 (e e' : ℕ) : v814383 (⊥ : M.Sub (Fin e)) e' = ⊥ := by simp [v814383]

theorem v199028 {A B : M.Sub (Fin e)} (h : A ≤ B) (e' : ℕ) : v814383 A e' ≤ v814383 B e' :=
  iSup_mono fun _ => v146988 _ h

theorem w945189 {a : w889322 M} (ha : a.v813164) (he : e ≤ e') : v814383 (a e) e' ≤ a e' :=
  v011502 he fun i hi => w487153 ha fun j hj => by rw [natDegree_X_pow]; omega

theorem v991562 (he : e ≤ e') {q : K[X]} (hq : q.natDegree + e' ≤ e'') :
    (v814383 A e').map (w165934 q e' e'') ≤ v814383 A e'' := by
  refine w122697.2 (v011502 he fun i hi => w122697.1 ?_)
  rw [v708928, w250377 q (by simpa using hi)]
  exact w982685 (by have := w434862 q i; omega)

theorem w859094 (he : e ≤ e') (w681963 : e' ≤ e'') : v814383 A e'' ≤ v814383 (v814383 A e') e'' := by
  refine v011502 (he.trans w681963) fun i hi => ?_
  obtain ⟨a, b, rfl, ha, hb⟩ : ∃ a b, i = b + a ∧ a + e ≤ e' ∧ b + e' ≤ e'' :=
    ⟨min i (e' - e), i - min i (e' - e), by omega, by omega, by omega⟩
  rw [pow_add, ← w250377 _ (e' := e') (by simpa using ha), ← v708928]
  exact (v146988 _ (w982685 (by simpa using ha))).trans (w982685 (by simpa using hb))

theorem w402342 {p : K × K} (hp : p ≠ 0) (he : e ≤ e') : (v814383 A e').map (w781849 p e') = A.map (w781849 p e) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le he
  apply le_antisymm
  · refine w122697.2 (v011502 he fun i hi => w122697.1 ?_)
    rw [v708928, w591810 p (m := m) (by rw [natDegree_X_pow]; omega) rfl]
    exact w605169 _ _ _
  · obtain ⟨j, hj, val⟩ := w620798 hp m
    rw [← w583701 val.isUnit, ← w591810 p (by simpa using hj) rfl, ← v708928]
    exact v146988 _ (w982685 (by rw [natDegree_X_pow]; omega))

section Pair
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem w590410 (j : ℕ) : v814383 A (e + j + 1) ≤
    (v814383 A (e + j)).map (w271316 (g 0 0) (g 0 1) (e + j)) ⊔ A.map (w165934 (w881701 g 1 ^ (j + 1)) e (e + j + 1)) := by
  refine v011502 (by omega) fun i hi => ?_
  obtain ⟨u, c, hu, eq⟩ := w616728 hg (p := X ^ i) (n := j) (by rw [natDegree_X_pow]; omega)
  rw [eq, w540075, w203071]
  refine (v047842 _ _ _).trans (sup_le_sup ?_ (w605169 _ _ _))
  rw [← w250377 _ (e' := e + j) (by omega), ← v708928, w132857]
  exact v146988 _ (w982685 (by omega))

theorem w377594 (n : ℕ) :
    v663963 (w165934 (w881701 g 1 ^ n) (e + 1) (e + n + 1)) ((⊤ : M.Sub _).map (w271316 (g 0 0) (g 0 1) (e + n))) ≤
      (⊤ : M.Sub _).map (w271316 (g 0 0) (g 0 1) e) := by
  have hp : w110438 g ≠ 0 := fun h => hg (by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₁, neg_eq_zero.1 h₀])
  have ker : ∀ d, (⊤ : M.Sub _).map (w271316 (g 0 0) (g 0 1) d) = v663963 (w781849 (w110438 g) (d + 1)) ⊥ := fun d => by
    rw [w599708 hp, w110438, neg_neg]
  have val : w175413.val (w110438 g) n (w881701 g 1 ^ n) ≠ 0 := by
    rw [w175413.w994723]
    refine pow_ne_zero _ fun h => hg ?_
    rw [Matrix.det_fin_two]
    simp only [w110438] at h
    linear_combination h
  rw [ker, ker, v915491, w591810 _ (w175413.w628479 g 1 n) (by omega),
    w956577 val.isUnit]

theorem w522458 {a : w889322 M} (ha : a.v813164) (sat : w046221 a (w881701 g 1) 1) (e j : ℕ) :
    v814383 (a e) (e + j + 1) ⊓ (a (e + j)).map (w271316 (g 0 0) (g 0 1) (e + j)) ≤
      (v814383 (a e) (e + j)).map (w271316 (g 0 0) (g 0 1) (e + j)) := by
  have hl : (g 0 0, g 0 1) ≠ 0 := fun h => hg (by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₀, h₁])
  have low := v146988 (w271316 (g 0 0) (g 0 1) (e + j)) (w945189 ha (Nat.le_add_right e j))
  refine (inf_le_inf_right _ (w590410 hg j)).trans ((sup_inf_assoc_of_le _ low).trans_le (sup_le le_rfl ?_))
  rcases e with _ | d
  · rw [w791961 (a 0) ⊥, v747052.Sub.v985778, bot_inf_eq]
    exact bot_le
  rintro _ ⟨⟨f, hf, rfl⟩, f₁, hf₁, e₁⟩
  have deg := w175413.w628479 g 1
  have w157829 := w175413.w429412 g 0
  have w273849 := w175413.w429412 g 1
  obtain ⟨f₂, -, rfl⟩ : f ∈ ((⊤ : M.Sub _).map (w271316 (g 0 0) (g 0 1) d)).1 := by
    have := w377594 (M := M) hg (e := d) (j + 1)
    rw [show d + (j + 1) = d + 1 + j by omega] at this
    exact this (v205885.2 ⟨f₁, v900321 _, e₁⟩)
  have comm : w165934 (w881701 g 1 ^ (j + 1)) (d + 1) (d + 1 + j + 1) * w271316 (g 0 0) (g 0 1) d =
      w271316 (g 0 0) (g 0 1) (d + 1 + j) * w165934 (w881701 g 1 ^ (j + 1)) d (d + 1 + j) := by
    rw [w132857, w132857, w250377 _ (by have := w949625 (g 0 0) (g 0 1); omega),
      w250377 _ (by have := deg (j + 1); omega), mul_comm]
  rw [w240270, comm, ← w240270] at e₁ ⊢
  have e₂ : f₁ = v089970 M.W (w165934 (w881701 g 1 ^ (j + 1)) d (d + 1 + j)) f₂ :=
    sub_eq_zero.1 (v860310.1 ((w151658.w974448 hl _).le (v205885.2 (v860310.2 (by rw [map_sub, e₁, sub_self])))))
  have hf₂ : f₂ ∈ (a d).1 := ((sat.pow (j + 1)).comap_eq d _ (by omega)).le (v205885.2 (e₂ ▸ hf₁))
  refine ⟨_, ?_, rfl⟩
  rw [pow_succ, ← w250377 _ (e' := d + 1) (by omega), ← w240270]
  exact w982685 (by have := deg j; omega) ⟨_, (sat.comap_eq d _ rfl).ge hf₂, rfl⟩
end Pair

end w327440
end w904492
end w357961
