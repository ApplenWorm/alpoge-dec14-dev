import P.M93338
import P.M10167

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w906888
open w439130.w000119 (w922033 w701306 w507319 w798814 w182598 v258190 w336478 w839360 w318563
  w579027 v124726)
open w439130.w000119.w851393 (w434807 w685179 w378666 w538738 w724118 w153624
  w293803 v224228
  w646540 w751511)
open w357961.w560388.w574028 (ex w179394)

namespace w456977
open w748091 w109747

section Free
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

variable (p K r m) in
def w583284 (u : v973332 (w049505 r m)) : Subring (WittVector p (v129527 K (w049505 r m))) :=
  (WittVector.map (supported K {v : v973332 (w049505 r m) | v ≠ u}).val.toRingHom).range

theorem w931003 {u : v973332 (w049505 r m)} {x : WittVector p (v129527 K (w049505 r m))} :
    x ∈ w583284 p K r m u ↔ ∀ j, x.coeff j ∈ supported K {v : v973332 (w049505 r m) | v ≠ u} := by
  constructor
  · rintro ⟨x', rfl⟩ j
    rw [WittVector.map_coeff]
    exact (x'.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨x.coeff j, h j⟩, ?_⟩
    ext j
    simp [WittVector.map_coeff]

theorem w816014 {u : v973332 (w049505 r m)} {x : WittVector p (v129527 K (w049505 r m))}
    (hx : x ∈ w583284 p K r m u) (j : ℕ) : u ∉ (x.coeff j).vars := fun h => by
  have := mem_supported.1 (w931003.1 hx j) (Finset.mem_coe.2 h)
  exact this rfl

theorem w476476 (u : v973332 (w049505 r m)) (c : WittVector p K) :
    WittVector.map (C : K →+* v129527 K (w049505 r m)) c ∈ w583284 p K r m u :=
  w931003.2 fun j => by
    rw [WittVector.map_coeff]
    exact Subalgebra.algebraMap_mem _ _

theorem w577888 {u : v973332 (w049505 r m)} {l : w667447 r} (hl : l ≠ u.1.1) :
    w317477 p (w049505 r m) K l ∈ w583284 p K r m u :=
  w931003.2 fun j => by
    simp only [w317477, WittVector.coeff_mk]
    split_ifs with h
    · exact (X_mem_supported (R := K)).2 fun he => hl (by rw [← he])
    · exact zero_mem _

theorem w959750 {u : v973332 (w049505 r m)} {c : v129527 K (w049505 r m)}
    (hc : c ∈ supported K {v : v973332 (w049505 r m) | v ≠ u}) :
        WittVector.teichmuller p c ∈ w583284 p K r m u :=
  ⟨WittVector.teichmuller p ⟨c, hc⟩, by rw [WittVector.map_teichmuller]; rfl⟩

theorem w424772 [CharP K p] (hInv : w434807) (y : WittVector p (v129527 K (w049505 r m))) :
    ∃ w : WittVector p (v129527 K (w049505 r m)),
      WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
      (∀ lam : ℝ, 0 ≤ lam → w366165 p K r m 1 lam y → w366165 p K r m 1 (m * lam) w) ∧
      ∀ u, y ∈ w583284 p K r m u → w ∈ w583284 p K r m u := by
  classical
  obtain ⟨w, h1, h2, h3⟩ := hInv p K (w049505 r m) m y
  refine ⟨WittVector.mk p fun j => if j ≤ m then w.coeff j else 0, ?_, ?_, ?_⟩
  · have ht : WittVector.truncate (m + 1)
        (WittVector.mk p fun j => if j ≤ m then w.coeff j else 0) =
        WittVector.truncate (m + 1) w := by
      ext i
      simp [WittVector.coeff_truncate, Nat.lt_succ_iff.mp i.2]
    rw [map_mul, ht, ← map_mul, h1]
  · intro lam w605702 hy j hj
    simp only [WittVector.coeff_mk, hj, ↓reduceIte]
    exact h2 1 lam w605702 (fun _ => zero_le_one) hy j hj
  · intro u hy
    refine w931003.2 fun j => ?_
    simp only [WittVector.coeff_mk]
    split_ifs with hj
    · refine mem_supported.2 fun v w573381 => ?_
      intro he
      exact h3 u (fun i _ => w816014 hy i) j hj (he ▸ w573381)
    · exact zero_mem _

end Free

section Algebra
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem w256534 (c : K) : (C c : v129527 K (w049505 r m)) ∈ w271546 p (w049505 r m) K 1 0 := by
  classical
  refine w606670.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]
    exact (map_zero (Finsupp.weight fun v : v973332 (w049505 r m) =>
        (1 : w667447 r → ℝ) v.1.1 * w269440 p v)).le
  · exact absurd rfl ha

theorem w457007 {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    w479220 p K r m (w673526 p K r K' g₀ θ s₀ n₀ M) 1 =
      WittVector.map C n₀ * w151515 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) -
        (∏ j, w317477 p (w049505 r m) K (w667447.v804236 j) ^ ex r j) * w317477 p
            (w049505 r m) K w667447.w433116 := by
  rw [w116072]
  simp [w479220, w673526, w597723, eval₂_prod]

omit [Fact p.Prime] in
theorem w637782 (G : ℕ) :
    w199037 p (w049505 r m) K (w314870 K r) ^ G = ∏ j,
            w569591 p K r m (w667447.v804236 j) ^ ((ex r j - 1) * G) := by
  rw [w314870, map_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, ← pow_mul]
  rfl

theorem w336196 [CharP K p] {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    w199037 p (w049505 r m) K (map (v224228 p K m) (w673526 p K r K' g₀ θ s₀ n₀ M 4)) =
      w569591 p K r m w667447.w073645 * w569591 p K r m w667447.w136368 +
        w569591 p K r m w667447.w214677 * w569591 p K r m w667447.v198511 - C (v224228 p K m M) := by
  simp [w673526, w597723, w569591, MvPolynomial.algebraMap_eq]

theorem w858994 {h : MvPolynomial (Fin 2) K} {n : ℕ} (hh : h.IsHomogeneous n) :
    w199037 p (w049505 r m) K (aeval ![X w667447.w136368, X w667447.v198511] h) ∈ w271546 p
            (w049505 r m) K 1 n := by
  rw [h.as_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hw : d 0 + d 1 = n := by
    have := hh (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [aeval_monomial, map_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
    AlgHom.commutes, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  refine w579604 (w294710 (w539713 (w363777 1 w667447.w136368) (d 0))
    (w539713 (w363777 1 w667447.v198511) (d 1))) ?_
  rw [← hw]
  simp

theorem w741069 {n : ℕ} (y : Fin n → w667447 r) (N : Fin n → ℕ) (S : Finset (Fin n))
    {γ : ℝ} :
    ∀ {Q R : v129527 K (w049505 r m)}, Q ∈ w271546 p (w049505 r m) K 1 γ →
      Q = (∏ j ∈ S, w569591 p K r m (y j) ^ N j) * R → R ∈ w271546 p (w049505 r m) K 1 γ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro Q R hQ h
    rw [Finset.prod_empty, one_mul] at h
    rwa [← h]
  | insert a S ha ih =>
    intro Q R hQ h
    rw [Finset.prod_insert ha, mul_assoc] at h
    have h' := w476849 p K r m (y a) (N a) Q _ 1 γ h hQ
    refine ih (w579604 h' ?_) rfl
    simp only [Pi.one_apply, mul_one]
    linarith [(Nat.cast_nonneg (N a) : (0 : ℝ) ≤ N a)]

end Algebra

theorem w831595 {s l m e : ℕ} (he : 2 ≤ e) (hl : 5 * s + 2 ≤ l) :
    (((e - 1) * w798814 s l m : ℕ) : ℝ) ≤
      ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((e : ℝ) - 1) * l - s * e) - (e + m + 1) := by
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by omega⟩
  unfold w798814 w355979
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 * s + 1 ≤ l), show e + 2 - 1 =
      e + 1 by omega]
  push_cast
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [mul_nonneg (mul_nonneg hs he0) (sq_nonneg ((m : ℝ) + 1)),
      mul_nonneg he0 (sq_nonneg (m : ℝ)),
    mul_nonneg he0 hm, sq_nonneg (m : ℝ)]

theorem w513977 {q r s l m κ : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    2 * w701306 q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * w839360 s l m ≤
        w153624 q r s l m κ := by
  unfold w153624
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  unfold w336478
  have w306891 : 16 ≤ r ^ 4 := by
    have := Nat.pow_le_pow_left hr 4
    simpa using this
  have w367731 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hq4 : q * 16 ≤ q * r ^ 4 := Nat.mul_le_mul_left q w306891
  have w807921 : r ^ 4 ≤ q * r ^ 4 := Nat.le_mul_of_pos_left _ hq
  have hA : 32 ≤ 100 * q * r ^ 4 := by nlinarith
  have hB : 16 * (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) ≤ 100 * q * r ^ 4 := by nlinarith
  have hle : w839360 s l m + w701306 q s l m ≤
      w182598 q m + w839360 s l m + w701306 q s l m + w318563 1 q s l m κ (1 + 1) := by omega
  calc (2 * w701306 q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * w839360 s l m) * 16
      = 32 * w701306 q s l m + 16 * (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * w839360 s l m := by ring
    _ ≤ 100 * q * r ^ 4 * w701306 q s l m + 100 * q * r ^ 4 * w839360 s l m :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hA) (Nat.mul_le_mul_right _ hB)
    _ = 100 * q * r ^ 4 * (w839360 s l m + w701306 q s l m) := by ring
    _ ≤ 100 * q * r ^ 4 * (w182598 q m + w839360 s l m + w701306 q s l m + w318563 1 q s l m κ
        (1 + 1)) :=
        Nat.mul_le_mul_left _ hle
    _ = 100 * 1 * q * r ^ 4 * (w182598 q m + w839360 s l m + w701306 q s l m + w318563 1 q s l m κ
        (1 + 1)) := by
        ring

def w527032 (q r m : ℕ) : ℝ := (m + 1) * q + q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1 + m * q

end w456977

open w456977 w109747 w748091 in
theorem w156499 : w456977 := by
  intro hInv hW hRoot w285542 w598609 w887421 q s l m κ r k hq hr hl hk p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀
      hn₀ hM P N₀
    hP hhom
  classical
  by_cases hP0 : P = 0
  · simp [hP0]
  have hω : ∀ l : w667447 r, (0 : ℝ) ≤ (1 : w667447 r → ℝ) l := fun _ => zero_le_one
  have hU : ∀ l : w667447 r, w366165 p K r m 1 1 (w317477 p (w049505 r m) K l) :=
      fun l => w366165.w317477 hW hω l
  have hPdeg : P ∈ w271546 p _ K 1 ((v258190 s l m : ℕ) : ℝ) := by
    have h := (Submodule.mem_inf.1 hP).1
    have he : (2 * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + s))) = ((v258190 s l m : ℕ) : ℝ) := by
      unfold v258190 w355979
      push_cast
      ring
    rwa [he] at h
  have hframe : ∀ v (e : ℕ), 1 ≤ e → e ≤ r ^ 2 →
      P ∈ w579027 p K m (θ v) e (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((e : ℝ) - 1) * l - s * e)) := by
    intro v e h1 h2
    have h := (Submodule.mem_inf.1 hP).2
    simp only [Submodule.mem_iInf] at h
    exact h v e h1 h2
  have hN : N₀ ≤ p ^ m * v258190 s l m := (w491473 hhom).2 _ hP0 hPdeg
  have w800137 := w490000 hq hr hk
  have w732115 : (v258190 s l m : ℝ) ≤ k := by exact_mod_cast w800137
  have hD1 : 1 ≤ v258190 s l m := by
    unfold v258190 w355979
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by positivity)) (by omega)
  have w578897 : 1 ≤ k := hD1.trans w800137
  have w190203 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hD0 : (0 : ℝ) ≤ v258190 s l m := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ ((r : ℝ) ^ 2 + 1) * r ^ 2 := by positivity
  have w437587 : 0 ≤ w527032 q r m := by unfold w527032; positivity
  obtain ⟨c', hc'⟩ : ∃ c' : WittVector p K, c' * n₀ = 1 := ⟨↑hn₀.unit⁻¹, IsUnit.val_inv_mul hn₀⟩
  obtain ⟨w728383, hPp⟩ : ∃ w728383 : WittVector p (v129527 K (w049505 r m)),
      w728383 = ∏ j, w317477 p (w049505 r m) K (w667447.v804236 j) ^ ex r j := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : WittVector p (v129527 K (w049505 r m)),
      Y = WittVector.map C c' * w728383 * w317477 p (w049505 r m) K w667447.w433116 := ⟨_, rfl⟩
  have hsplit : w151515 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C c' * w479220 p K r m
          (w673526 p K r (w182598 q m) g₀ θ s₀ n₀ M) 1 + Y := by
    have h1 : WittVector.map (C : K →+* v129527 K (w049505 r m)) c' * WittVector.map C n₀ = 1 := by
      rw [← map_mul, hc', map_one]
    rw [w457007, hY, hPp]
    linear_combination (-w151515 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) * h1
  have w745081 : ∀ t : WittVector p K, w366165 p K r m 1 1
      (w317477 p (w049505 r m) K w667447.v198511 - WittVector.map C t * w317477 p
          (w049505 r m) K w667447.w136368) := fun t => by
    have h := (hU w667447.v198511).v121055 hW hω zero_le_one (by norm_num)
      ((w366165.const hW hω t).mul hW hω le_rfl zero_le_one (hU w667447.w136368))
    exact h.mono (by norm_num)
  have hy : ∀ v, w366165 p K r m 1 q (w207692 p K r m g₀ θ v) := fun v => by
    have h := (w366165.const (r := r) (m := m) hW hω g₀).mul hW hω le_rfl
      (mul_nonneg (Nat.cast_nonneg _) zero_le_one)
      (w366165.v227210 hW hω zero_le_one (Finset.univ.erase v)
          (fun w => w317477 p (w049505 r m) K w667447.v198511 -
        WittVector.map C (θ w) * w317477 p (w049505 r m) K w667447.w136368) fun w _ => w745081 (θ w))
    unfold w207692
    refine h.mono ?_
    rw [zero_add, mul_one, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
        Fintype.card_fin]
    exact_mod_cast Nat.sub_le q 1
  have w784762 : w366165 p K r m 1 q (w151515 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) := by
    rw [w116072]
    refine ((w366165.const hW hω g₀).mul hW hω le_rfl (mul_nonneg (Nat.cast_nonneg _) zero_le_one)
      (w366165.v227210 hW hω zero_le_one Finset.univ (fun u => w317477 p (w049505 r m) K w667447.v198511 -
        WittVector.map C (θ u) * w317477 p (w049505 r m) K w667447.w136368) fun u _ =>
            w745081 (θ u))).mono (le_of_eq ?_)
    simp
  have w274125 : w366165 p K r m 1 (((r : ℝ) ^ 2 + 1) * r ^ 2) w728383 := by
    rw [hPp]
    have h := w366165.v227210 (p := p) (K := K) (r := r) (m := m) hW hω
        (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 2)
      Finset.univ (fun j => w317477 p (w049505 r m) K (w667447.v804236 j) ^ ex r j) fun j _ =>
        ((hU _).pow hW hω zero_le_one (ex r j)).mono (by
          rw [mul_one]
          exact_mod_cast (w179394 (by omega) j).2)
    refine h.mono (le_of_eq ?_)
    simp
  have w776505 : w366165 p K r m 1 (((r : ℝ) ^ 2 + 1) * r ^ 2 + 1) Y := by
    rw [hY]
    refine (((w366165.const hW hω c').mul hW hω le_rfl hS0 w274125).mul hW hω
        (by positivity) zero_le_one
      (hU w667447.w433116)).mono (le_of_eq ?_)
    ring
  have hrel : w366165 p K r m 1 (q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1)
      (w479220 p K r m (w673526 p K r (w182598 q m) g₀ θ s₀ n₀ M) 1) := by
    rw [w457007, ← hPp]
    refine (((w366165.const hW hω n₀).mul hW hω le_rfl w190203 w784762).v121055 hW hω (by positivity)
        (by positivity)
      (w274125.mul hW hω hS0 zero_le_one (hU w667447.w433116))).mono ?_
    exact max_le (by linarith) (by linarith)
  choose w hw1 w503105 w466624 using fun v => w424772 (r := r) (m := m) hInv
      (w207692 p K r m g₀ θ v)
  have w370486 : ∀ v j, w207692 p K r m g₀ θ v ∈ w583284 p K r m
      (w662309.w057773 r m (w667447.v804236 j)) :=
    fun v j => Subring.mul_mem _ (w476476 _ g₀)
        (Subring.prod_mem _ fun u _ => Subring.sub_mem _
      (w577888 (by intro h; cases h))
          (Subring.mul_mem _ (w476476 _ _) (w577888 (by intro h; cases h))))
  have w432456 : ∀ v, ∃ R, R ∈ w271546 p (w049505 r m) K 1
      ((((m : ℝ) + 1) * q + w527032 q r m) * v258190 s l m) ∧
      (w207692 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * v258190 s l m)) * ev K _
          (w454515 p K r m) P -
          w199037 p (w049505 r m) K (w314870 K r) ^ w798814 s l m * R ∈
        w635708 p K r m k (w673526 p K r (w182598 q m) g₀ θ s₀ n₀ M) *
          w271546 p (w049505 r m) K 1 ((w527032 q r m + m * q + (m + 1) * q) * v258190 s l m) := by
    intro v
    have w740422 : (0 : ℝ) ≤ ((m : ℝ) + 1) * q := by positivity
    have hc : (w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        w271546 p (w049505 r m) K 1 (((m : ℝ) + 1) * q / p ^ m) := by
      have := w539713 (hy v).v925346 (m + 1)
      rw [mul_div_assoc]
      push_cast at this
      exact this
    have hL := ((w366165.w742607 hW hω w740422 hc).mul hW hω w740422 zero_le_one (hU w667447.w136368)).mono
      (show ((m : ℝ) + 1) * q + 1 ≤ w527032 q r m by unfold w527032; nlinarith)
    have hwc : w366165 p K r m 1 (m * q) (w v) := w503105 v q w190203 (hy v)
    have w638798 := w776505.mul hW hω (by positivity) (by positivity) hwc
    have hX2 := (((w366165.const hW hω (θ v)).mul hW hω le_rfl w437587 hL).add hW hω (by linarith)
        (by positivity)
      w638798).mono (max_le (by linarith) (by unfold w527032; nlinarith))
    have w238992 := (((w366165.const hW hω c').mul hW hω le_rfl (by positivity) hrel).mul hW hω
        (by positivity)
      (by positivity) hwc).mono (show 0 + (q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1) + m * q ≤
          w527032 q r m by
        unfold w527032; nlinarith)
    have h1 := hRoot p K r m k q g₀ θ v (w673526 p K r (w182598 q m) g₀ θ s₀ n₀ M) 1 c' Y
        (w v) P N₀
      (v258190 s l m) (w527032 q r m) (m * q) (hw1 v) hsplit hhom hN w732115 w437587
          (by positivity) hL hX2 hwc
    have hcF : ∀ j, (w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        supported K {x : v973332 (w049505 r m) | x ≠ w662309.w057773 r m (w667447.v804236 j)} := fun j =>
      Subalgebra.pow_mem _ (w931003.1 (w370486 v j) 0) _
    have w908336 : ∀ j, WittVector.teichmuller p ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        w317477 p (w049505 r m) K w667447.w136368 ∈ w583284 p K r m
                (w662309.w057773 r m (w667447.v804236 j)) := fun j =>
      Subring.mul_mem _ (w959750 (hcF j)) (w577888 (by intro h; cases h))
    generalize WittVector.teichmuller p ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
      w317477 p (w049505 r m) K w667447.w136368 = L at h1 hL hX2 w908336
    generalize WittVector.map C c' * w479220 p K r m
        (w673526 p K r (w182598 q m) g₀ θ s₀ n₀ M) 1 *
      w v = E at h1 w238992
    have w800715 := w646540 p K (w049505 r m) m 1 P
        ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E]
      (w527032 q r m) (v258190 s l m) w437587 hω (fun i j hj => by
        fin_cases i
        · exact ⟨hL j hj, by simp⟩
        · exact ⟨hX2 j hj, w238992 j hj⟩) hPdeg
    have w157548 : ∀ j, ∃ R, w293803 p K m P ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E] =
        w569591 p K r m (w667447.v804236 j) ^ ((ex r j - 1) * w798814 s l m) * R := by
      intro j
      by_cases he : ex r j ≤ 1
      · exact ⟨_, by rw [Nat.sub_eq_zero_of_le he, zero_mul, pow_zero, one_mul]⟩
      replace he : 2 ≤ ex r j := by omega
      have w760261 : Y * w v = w317477 p (w049505 r m) K (w667447.v804236 j) ^ ex r j *
          (WittVector.map C c' * (∏ j' ∈ Finset.univ.erase j,
              w317477 p (w049505 r m) K (w667447.v804236 j') ^ ex r j') *
            w317477 p (w049505 r m) K w667447.w433116 * w v) := by
        rw [hY, hPp, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        ring
      rw [w760261]
      have w732912 : WittVector.map C c' * (∏ j' ∈ Finset.univ.erase j,
          w317477 p (w049505 r m) K (w667447.v804236 j') ^ ex r j') *
          w317477 p (w049505 r m) K w667447.w433116 * w v ∈ w583284 p K r m
                  (w662309.w057773 r m (w667447.v804236 j)) :=
        Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _ (w476476 _ c')
        (Subring.prod_mem _ fun j' hj' => Subring.pow_mem _ (w577888 (by
          intro h
          exact Finset.ne_of_mem_erase hj' (Sum.inr_injective h))) _))
        (w577888 (by intro h; cases h))) (w466624 v _ (w370486 v j))
      exact w285542 p K r m (θ v) (ex r j) _ P (w667447.v804236 j) _ _ _ _
        (hframe v (ex r j) (w179394 (by omega) j).1 (w179394 (by omega) j).2) (w831595 he hl)
        fun i _ => ⟨w816014 (w908336 j) i, w816014 w732912 i⟩
    generalize w293803 p K m P ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E] = Q at h1 w800715 w157548
    obtain ⟨R', hR'⟩ := w598609 p K r m (r ^ 2 + 1) (fun j => w667447.v804236 j)
        (fun j => (ex r j - 1) * w798814 s l m)
      Q (fun a b h => Sum.inr_injective h) w157548
    have w480605 := w741069 _ _ Finset.univ w800715 hR'
    refine ⟨((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * v258190 s l m - N₀) * R',
      w579604 (w294710 (w539713 hc _) w480605) ?_, ?_⟩
    · have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
      have hE : ((p ^ m * v258190 s l m - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * v258190 s l m := by
        exact_mod_cast Nat.sub_le _ _
      have h2 : ((p ^ m * v258190 s l m - N₀ : ℕ) : ℝ) * (((m : ℝ) + 1) * q / p ^ m) ≤
          ((m : ℝ) + 1) * q * v258190 s l m :=
        calc _ ≤ ((p : ℝ) ^ m * v258190 s l m) * (((m : ℝ) + 1) * q / p ^ m) :=
              mul_le_mul_of_nonneg_right hE (by positivity)
          _ = ((m : ℝ) + 1) * q * v258190 s l m := by field_simp
      nlinarith
    · rw [show w199037 p (w049505 r m) K (w314870 K r) ^ w798814 s l m *
          (((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * v258190 s l m - N₀) * R') =
          ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * v258190 s l m - N₀) * Q by
        rw [hR', w637782]
        ring]
      exact h1
  choose R w914978 w465604 using w432456
  have hg' : v224228 p K m g₀ ≠ 0 := (hg₀.map (v224228 p K m)).ne_zero
  have w425588 : Function.Injective fun v => v224228 p K m (θ v) :=
      fun a b h => hθ (iterateFrobenius_inj K p m h)
  have w125809 : 2 * (w701306 q s l m : ℝ) + 2 * (w527032 q r m + (m + 1) * q) * v258190 s l m ≤
      w153624 q r s l m κ := by
    have h : ((2 * w701306 q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * w839360 s l m : ℕ) : ℝ) ≤
        w153624 q r s l m κ := by exact_mod_cast w513977 (s := s) (l := l) (m := m) (κ := κ) hq hr
    have hC : (w839360 s l m : ℝ) = (m + 1) * v258190 s l m := by
      unfold w839360
      push_cast
      ring
    push_cast at h
    rw [hC] at h
    unfold w527032
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith [mul_nonneg (mul_nonneg w190203 (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)) hD0,
      mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ) ^ 4 + 2 * r ^ 2 + 2) hm0) hD0]
  have w453616 : 1 ≤ w527032 q r m := by
    unfold w527032
    nlinarith [mul_nonneg hm0 w190203]
  have hK0 : (0 : ℝ) ≤ w701306 q s l m := Nat.cast_nonneg _
  set Z := (Submodule.span K {w199037 p (w049505 r m) K (w314870 K r) ^ w798814 s l m} ⊔
    w635708 p K r m k (w673526 p K r (w182598 q m) g₀ θ s₀ n₀ M)) *
      w271546 p (w049505 r m) K 1 (w153624 q r s l m κ : ℝ) with w512847
  have w094024 : ∀ {x : v129527 K (w049505 r m)} {γ : ℝ}, γ ≤ w153624 q r s l m κ →
      x ∈ w635708 p K r m k (w673526 p K r (w182598 q m) g₀ θ s₀ n₀ M) * w271546 p
          (w049505 r m) K 1 γ →
        x ∈ Z := fun hγ hx =>
    SetLike.le_def.1 (mul_le_mul' le_sup_right fun y hy => w579604 hy hγ) hx
  have w559747 : ∀ {x : v129527 K (w049505 r m)} {γ : ℝ}, γ ≤ w153624 q r s l m κ →
      x ∈ w271546 p (w049505 r m) K 1 γ →
      w199037 p (w049505 r m) K (w314870 K r) ^ w798814 s l m * x ∈ Z := fun hγ hx =>
    Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
        (w579604 hx hγ)
  have w888126 : ev K _ (w454515 p K r m) P ∈ w271546 p (w049505 r m) K 1 (v258190 s l m) := by
    have h := w751511 p K (w049505 r m) m 1 2 (w454515 p K r m) 1
        (v258190 s l m) P zero_le_one hω
      (fun i j hj => by
        fin_cases i
        · simpa [w454515] using hU w667447.w136368 j hj
        · simpa [w454515] using hU w667447.v198511 j hj) hPdeg
    rwa [one_mul] at h
  have hmono : ∀ i ≤ w701306 q s l m, (w569591 p K r m w667447.w073645 ^ i *
      w569591 p K r m w667447.w214677 ^ (w701306 q s l m - i)) *
        (w569591 p K r m w667447.w136368 ^ i * w569591 p K r m w667447.v198511 ^ (w701306 q s l m - i)) *
          ev K _ (w454515 p K r m) P ∈ Z := by
    intro i hi
    obtain ⟨hh, w502788, hsum⟩ := w887421 K q (w839360 s l m) (w701306 q s l m) (v224228 p K m g₀)
      (fun v => v224228 p K m (θ v)) hq hg' w425588 (w834614 hl)
          (X 0 ^ i * X 1 ^ (w701306 q s l m - i)) (by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul
            (isHomogeneous_X_pow (1 : Fin 2) (w701306 q s l m - i))
        rwa [Nat.add_sub_cancel' hi] at this)
    have w640775 : w569591 p K r m w667447.w136368 ^ i * w569591 p K r m w667447.v198511 ^ (w701306 q s l m - i) =
        ∑ v, w199037 p (w049505 r m) K (aeval ![X w667447.w136368, X w667447.v198511] (hh v)) *
          (w207692 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * v258190 s l m)) := by
      have h := congrArg (fun f => w199037 p (w049505 r m) K
          (aeval ![X w667447.w136368, X w667447.v198511] f)) hsum
      simp only [map_pow, map_sum, map_mul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          w309837] at h
      rw [w569591, w569591, h]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← pow_mul, w839360]
    have hμ : w569591 p K r m w667447.w073645 ^ i * w569591 p K r m
        w667447.w214677 ^ (w701306 q s l m - i) ∈
        w271546 p (w049505 r m) K 1 (w701306 q s l m) := by
      refine w579604 (w294710 (w539713 (w363777 1 w667447.w073645) i)
        (w539713 (w363777 1 w667447.w214677) _)) (le_of_eq ?_)
      simp [Nat.cast_sub hi]
    rw [w640775, Finset.mul_sum, Finset.sum_mul]
    refine Z.sum_mem fun v _ => ?_
    have w527667 := w858994 (p := p) (r := r) (m := m) (w502788 v)
    have w853737 : w199037 p (w049505 r m) K (aeval ![X w667447.w136368, X w667447.v198511] (hh v)) ∈
        w271546 p (w049505 r m) K 1 (w701306 q s l m) :=
      w579604 w527667 (by exact_mod_cast Nat.sub_le _ _)
    rw [show (w569591 p K r m w667447.w073645 ^ i * w569591 p K r m
        w667447.w214677 ^ (w701306 q s l m - i)) *
        (w199037 p (w049505 r m) K (aeval ![X w667447.w136368, X w667447.v198511] (hh v)) *
          (w207692 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * v258190 s l m))) *
            ev K _ (w454515 p K r m) P =
        w199037 p (w049505 r m) K (w314870 K r) ^ w798814 s l m *
          ((w569591 p K r m w667447.w073645 ^ i * w569591 p K r m
              w667447.w214677 ^ (w701306 q s l m - i)) *
            w199037 p (w049505 r m) K (aeval ![X w667447.w136368, X w667447.v198511] (hh v)) * R v) +
        (w199037 p (w049505 r m) K (aeval ![X w667447.w136368, X w667447.v198511] (hh v)) *
          (w569591 p K r m w667447.w073645 ^ i * w569591 p K r m
              w667447.w214677 ^ (w701306 q s l m - i))) *
          ((w207692 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * v258190 s l m)) *
              ev K _ (w454515 p K r m) P -
            w199037 p (w049505 r m) K (w314870 K r) ^ w798814 s l m * R v) by ring]
    refine Z.add_mem (w559747 ?_ (w294710 (w294710 hμ w853737) (w914978 v)))
        (w094024 ?_ (w923491 (w465604 v) (w294710 w853737 hμ)))
    · nlinarith [mul_nonneg (add_nonneg w437587 (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) * q)) hD0]
    · nlinarith [mul_nonneg (add_nonneg w437587 (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) * q)) hD0,
        mul_nonneg (by unfold w527032; nlinarith : (0 : ℝ) ≤
                         w527032 q r m + q - m * q + (m + 1) * q) hD0]
  obtain ⟨w084172, w836084⟩ : ∃ w084172 : v129527 K (w049505 r m), w084172 =
      w569591 p K r m w667447.w073645 * w569591 p K r m w667447.w136368 +
      w569591 p K r m w667447.w214677 * w569591 p K r m w667447.v198511 := ⟨_, rfl⟩
  have hLK : w084172 ^ w701306 q s l m * ev K _ (w454515 p K r m) P ∈ Z := by
    rw [w836084, add_pow, Finset.sum_mul]
    refine Z.sum_mem fun i hi => ?_
    have hi' : i ≤ w701306 q s l m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show (w569591 p K r m w667447.w073645 * w569591 p K r m w667447.w136368) ^ i *
        (w569591 p K r m w667447.w214677 * w569591 p K r m w667447.v198511) ^ (w701306 q s l m - i) *
          ((w701306 q s l m).choose i : v129527 K (w049505 r m)) * ev K _ (w454515 p K r m) P =
        (w701306 q s l m).choose i • ((w569591 p K r m w667447.w073645 ^ i *
          w569591 p K r m w667447.w214677 ^ (w701306 q s l m - i)) *
            (w569591 p K r m w667447.w136368 ^ i * w569591 p K r m w667447.v198511 ^ (w701306 q s l m - i)) *
              ev K _ (w454515 p K r m) P) by rw [nsmul_eq_mul]; ring]
    exact nsmul_mem (hmono i hi') _
  have h4 : w084172 - C (v224228 p K m M) ∈ w635708 p K r m k
      (w673526 p K r (w182598 q m) g₀ θ s₀ n₀ M) := by
    rw [w836084, ← w336196]
    exact w095574 p K r m k _ 4 w578897
  have w482864 : w084172 ∈ w271546 p (w049505 r m) K 1 2 := by
    rw [w836084]
    refine add_mem (w579604 (w294710 (w363777 1 _) (w363777 1 _)) ?_)
      (w579604 (w294710 (w363777 1 _) (w363777 1 _)) ?_) <;> norm_num
  have w969259 : (∑ i ∈ Finset.range (w701306 q s l m),
      w084172 ^ i * C (v224228 p K m M) ^ (w701306 q s l m - 1 - i)) ∈
      w271546 p (w049505 r m) K 1 (2 * w701306 q s l m) := by
    refine Submodule.sum_mem _ fun i hi =>
        w579604 (w294710 (w539713 w482864 i) (w539713 (w256534 _) _)) ?_
    have : (i : ℝ) ≤ w701306 q s l m := by exact_mod_cast (Finset.mem_range.1 hi).le
    rw [mul_zero, add_zero]
    linarith
  have w039145 : C (v224228 p K m M) ^ w701306 q s l m * ev K _ (w454515 p K r m) P ∈ Z := by
    rw [show C (v224228 p K m M) ^ w701306 q s l m * ev K _ (w454515 p K r m) P =
        w084172 ^ w701306 q s l m * ev K _ (w454515 p K r m) P - (w084172 - C (v224228 p K m M)) *
          ((∑ i ∈ Finset.range (w701306 q s l m),
              w084172 ^ i * C (v224228 p K m M) ^ (w701306 q s l m - 1 - i)) *
            ev K _ (w454515 p K r m) P) by
      linear_combination (ev K _ (w454515 p K r m) P) *
          (geom_sum₂_mul w084172 (C (v224228 p K m M)) (w701306 q s l m))]
    refine Z.sub_mem hLK (w094024 ?_ (Submodule.mul_mem_mul h4 (w294710 w969259 w888126)))
    nlinarith [mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ 2 * (w527032 q r m + (m + 1) * q) by nlinarith) hD0]
  have w266924 : v224228 p K m M ^ w701306 q s l m ≠ 0 := pow_ne_zero _ (hM.map (v224228 p K m)).ne_zero
  rw [show ev K _ (w454515 p K r m) P = (v224228 p K m M ^ w701306 q s l m)⁻¹ •
      (C (v224228 p K m M) ^ w701306 q s l m * ev K _ (w454515 p K r m) P) by
    rw [← C_pow, C_mul', inv_smul_smul₀ w266924]]
  exact Z.smul_mem _ w039145

end w439130.w906888.w042895.w851393
