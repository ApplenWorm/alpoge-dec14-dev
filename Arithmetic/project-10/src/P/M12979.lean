module
public import P.M05337
public import P.M81379
public import P.M62184

@[expose] public section

noncomputable section
namespace w439130.w966260.v534810.w191466
open w357961 MvPolynomial w439130.w966260.Core w439130.w966260.w738162 w439130.w966260.w930355

section Calculus
variable {σ : Type} {a b : ℕ} {P Q : MvPolynomial σ ℤ} {q q' : Polynomial (MvPolynomial σ ℤ)}

theorem w814784 (h : v992012 a P) (hab : a ≤ b) : v992012 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right two_pos hab)⟩

theorem w231464 : v992012 a (0 : MvPolynomial σ ℤ) := ⟨by simp, by simp⟩

theorem w002415 : v992012 a (1 : MvPolynomial σ ℤ) := ⟨by simp, w775602.le.trans Nat.one_le_two_pow⟩

theorem w721313 (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) :=
  ⟨(totalDegree_X i).le, (w289370 (Finsupp.single i 1) 1).le.trans (by norm_num)⟩

theorem w248387 (h : v992012 a P) (h' : v992012 b Q) : v992012 (a + b) (P * Q) :=
  (w848758 σ 2 a b P Q le_rfl).2.2.2.1 h h'

theorem w266155 (h : v992012 a P) {k n : ℕ} (hk : k ≤ n) : v992012 (a * n) (P ^ k) := by
  refine w814784 ?_ (Nat.mul_le_mul_left a hk)
  clear hk
  induction k with
  | zero => exact pow_zero P ▸ w002415
  | succ k ih => exact pow_succ P k ▸ w248387 ih h

theorem w524220 {ι : Type} (t : Finset ι) {f : ι → MvPolynomial σ ℤ} (h : ∀ i, v992012 a (f i)) {n : ℕ}
    (hn : t.card ≤ n) : v992012 (a * n) (∏ i ∈ t, f i) := by
  classical
  refine w814784 ?_ (Nat.mul_le_mul_left a hn)
  clear hn
  induction t using Finset.induction_on with
  | empty => exact w002415
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_add_one, add_comm]
    exact w248387 (h i) ih

theorem w903527 {τ : Type} (e : σ → τ) (h : v992012 a P) : v992012 (2 * a) (rename e P) := by
  rw [rename_eq_aeval]
  exact w814784 ((w848758 σ 2 a 1 P P le_rfl).2.2.2.2.2 τ (X ∘ e) h fun i => w721313 (e i))
    (by omega)

theorem w204526 (h : w596923 a q) (hab : a ≤ b) : w596923 b q :=
  ⟨h.1.trans hab, fun k => w814784 (h.2 k) hab⟩

theorem w599319 (h : v992012 a P) : w596923 a (Polynomial.C P) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [h, w231464]

theorem w463627 : w596923 1 (Polynomial.X : Polynomial (MvPolynomial σ ℤ)) := by
  refine ⟨Polynomial.natDegree_X_le, fun k => ?_⟩
  rw [Polynomial.coeff_X]
  split_ifs
  exacts [w002415, w231464]

theorem w444646 (h : v992012 a P) (h' : w596923 b q) : w596923 (a + b) (Polynomial.C P * q) :=
  ⟨(Polynomial.natDegree_C_mul_le P q).trans (h'.1.trans (Nat.le_add_left _ _)), fun k => by
    rw [Polynomial.coeff_C_mul]
    exact w248387 h (h'.2 k)⟩

theorem w533134 (h : w596923 a q) (h' : w596923 b q') : w596923 (2 * (a + b)) (q * q') := by
  have deg : (q * q').natDegree ≤ a + b := Polynomial.natDegree_mul_le.trans (Nat.add_le_add h.1 h'.1)
  refine ⟨deg.trans (by omega), fun k => ?_⟩
  by_cases hk : a + b < k
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (deg.trans_lt hk)]
    exact w231464
  have term : ∀ x : ℕ × ℕ, v992012 (a + b) (q.coeff x.1 * q'.coeff x.2) := fun x => w248387 (h.2 _) (h'.2 _)
  rw [Polynomial.coeff_mul]
  refine ⟨totalDegree_finsetSum_le fun x _ => (term x).1.trans (by omega), (w856059 _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (2 ^ (a + b)) fun x _ => (term x).2).trans ?_)⟩
  rw [Finset.Nat.card_antidiagonal, smul_eq_mul, two_mul (a + b), pow_add 2 (a + b) (a + b)]
  exact Nat.mul_le_mul_right _ ((Nat.succ_le_succ (not_lt.1 hk)).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self))

theorem w142686 (h : w596923 a q) (l : ℕ) : w596923 (4 ^ l * a) (q ^ l) := by
  induction l with
  | zero =>
    rw [pow_zero q, ← Polynomial.C_1]
    exact w599319 w002415
  | succ l ih =>
    have ha : a ≤ 4 ^ l * a := Nat.le_mul_of_pos_left a (by positivity)
    rw [pow_succ q, pow_succ' 4, mul_assoc]
    exact w204526 (w533134 ih h) (by omega)

end Calculus

variable {γ Φ B : Type} [Fintype B] {s A : ℕ}

theorem w357700 (𝓜 : v827334 γ s Φ B) (l c W D₀ : ℕ) (w379032 : w241067 B s A) :
    w950545 𝓜 l c W D₀ (w325435 𝓜 A l c W D₀ w379032) := by
  unfold w950545
  dsimp only
  refine ⟨fun f => by simp [w325435], rfl, fun f => ⟨rfl, rfl⟩, fun f i => ⟨rfl, rfl⟩,
    fun κ S _ x Θ => ⟨?_, fun f => ⟨fun a => ?_, ?_, fun i => ?_, ?_, ?_, fun i Ξ => ?_⟩⟩⟩
  · simp only [w325435, w232937, map_mul, map_pow, map_prod, w690462, w141111, w193859,
      IsUnit.mul_iff, isUnit_pow_iff (by omega : l + 1 ≠ 0), isUnit_pow_iff (by omega : A + W + D₀ + 1 ≠ 0),
      IsUnit.prod_univ_iff, Prod.forall, Bool.forall_bool]
  · have h := congrArg (w294026 κ x) (w570866 𝓜 A l (A + W + D₀ + 1) f (j := 1) (a := 0) (b := 0)
      (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, w690462, w141111, w193859] at h
    simp only [w325435, Sum.elim_inl, w183078, w956650, w956242, map_mul, w193859]
    linear_combination (x (.inr (f, true)) * w634623 κ (fun i => x (.inl i)) Θ (𝓜.el a)) * h
  · simp only [w325435, Sum.elim_inr, Sum.elim_inl, w183078, w956650, map_mul, w193859]
  · have he := f.w286961 i
    have h := congrArg (w294026 κ x) (w570866 𝓜 A l (A + W + D₀ + 1) f (j := 1)
      (a := (-(f.w891010 i + f.v874003)).toNat) (b := 0) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, w690462, w141111, w193859] at h
    simp only [w325435, Sum.elim_inr, w183078, w956650, w700724, w956242, map_mul, map_pow, w141111]
    linear_combination (x (.inr (f, false)) ^ (f.w891010 i + f.v874003).toNat *
      w634623 κ (fun i => x (.inl i)) Θ (𝓜.el (𝓜.inv (𝓜.fr f.1 i)))) * h
  · have hu := f.w389600 l c W
    have h := congrArg (w294026 κ x) (w570866 𝓜 A l (A + W + D₀ + 1) f (j := l)
      (a := f.w168884 l c W) (b := D₀) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, w690462, w141111, w193859] at h
    simp only [w325435, w183078, w956650, w700724, w956242]
    linear_combination (w634623 κ (fun i => x (.inl i)) Θ (𝓜.el (𝓜.w353116 f.1)) ^ l) * h
  · simp only [w325435, Option.elim, w183078, w956650, map_mul, w141111]
  · have he := f.w286961 i
    have h := congrArg (w294026 κ x) (w570866 𝓜 A l (A + W + D₀ + 1) f (j := 1)
      (a := (f.w891010 i).toNat) (b := 0) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, w690462, w141111, w193859] at h
    simp only [w325435, Option.elim, w183078, w956650, w954877, w700724, map_mul, map_pow, w141111]
    linear_combination (x (.inr (f, false)) ^ (-f.w891010 i).toNat * Ξ) * h

def w611554 (b n l E : ℕ) : ℕ := 2 * b * (l + 1) + 2 * E * n + 3 * E + 4 ^ l * (2 * b) + 1

theorem w536044 {𝓜 : v827334 γ s Φ B} {b n l c W D₀ E g : ℕ} (h : w674945 b 𝓜)
    (hn : Fintype.card (w241067 B s A) ≤ n) (hE : A + W + D₀ + 1 ≤ E) (hg : w611554 b n l E ≤ g)
    (w379032 : w241067 B s A) : w381917 g (w325435 𝓜 A l c W D₀ w379032) := by
  classical
  obtain ⟨hdl, hW, w298783, hmp, -⟩ := h
  have w876644 : ∀ {q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}, w596923 b q →
      w596923 (2 * b) (q.map (w036170 γ B s A)) := fun hq =>
    ⟨Polynomial.natDegree_map_le.trans (hq.1.trans (by omega)), fun k => by
      rw [Polynomial.coeff_map]
      exact w903527 _ (hq.2 k)⟩
  have dl : v992012 (2 * b) (w036170 γ B s A 𝓜.dl) := w903527 _ hdl
  have u : ∀ f : w241067 B s A, v992012 1 (w072187 (γ := γ) f) := fun _ => w721313 _
  have w : ∀ f : w241067 B s A, v992012 1 (w107080 (γ := γ) f) := fun _ => w721313 _
  have w585824 : ∀ f : w241067 B s A, v992012 (2 * E) ((w072187 (γ := γ) f * w107080 f) ^ (A + W + D₀ + 1)) := fun f =>
    w266155 (w248387 (u f) (w f)) hE
  have den : v992012 (2 * b * (l + 1) + 2 * E * n) (w232937 𝓜 A l (A + W + D₀ + 1)) :=
    w248387 (w266155 dl le_rfl) (w524220 _ w585824 hn)
  have cof : ∀ f j x y, v992012 (2 * b * (l + 1) + 2 * E * n + 1 * E + 1 * E)
      (w430335 𝓜 A l (A + W + D₀ + 1) f j x y) := fun f j x y =>
    w248387 (w248387 (w248387 (w266155 dl (Nat.sub_le _ _))
      (w524220 _ w585824 ((Finset.card_le_univ _).trans hn))) (w266155 (u f) ((Nat.sub_le _ _).trans hE)))
      (w266155 (w f) ((Nat.sub_le _ _).trans hE))
  have hb : 2 * b ≤ 4 ^ l * (2 * b) := Nat.le_mul_of_pos_left _ (by positivity)
  rw [w611554] at hg
  generalize 2 * b * (l + 1) + 2 * E * n = Z at den cof hg
  refine ⟨w814784 den (by omega), w204526 (w876644 hW) (by omega),
    fun f => w204526 (w444646 (cof _ _ _ _) (w142686 (w876644 (w298783 _)) l)) (by omega),
    ?_, ?_, ?_, ?_⟩
  · rintro f (a | _ | i)
    · exact w204526 (w444646 (w248387 (cof _ _ _ _) (w f)) (w876644 (w298783 a))) (by omega)
    · exact w204526 (w599319 (w248387 den (w f))) (by omega)
    · have he := f.w286961 i
      have hε : f.v874003 ≤ 1 := by
        unfold w241067.v874003
        split_ifs <;> omega
      have hk : (f.w891010 i + f.v874003).toNat ≤ E := by omega
      exact w204526 (w444646 (w248387 (cof _ _ _ _) (w266155 (u f) hk)) (w876644 (w298783 _)))
        (by omega)
  · rintro f (_ | i)
    · exact ⟨Nat.zero_le _, fun _ => w231464⟩
    · exact w204526 (w876644 (w298783 _)) (by omega)
  · rintro f (_ | i)
    · exact w204526 w463627 (by omega)
    · exact w204526 (w876644 (hmp _)) (by omega)
  · rintro f (_ | i)
    · exact w204526 (w599319 (w248387 den (u f))) (by omega)
    · have he := f.w286961 i
      have hk : (-f.w891010 i).toNat ≤ E := by omega
      exact w204526 (w444646 (w248387 (cof _ _ _ _) (w266155 (u f) hk)) w463627)
        (by omega)

theorem w414708 {b A' : ℕ} (hB : Fintype.card B ≤ b) (hs : s ≤ b) (hA : A ≤ A') :
    Fintype.card (w241067 B s A) ≤ b * (3 * (2 * A' + 1) ^ b) := by
  have card : Fintype.card (Set.Icc (-(A : ℤ)) A) ≤ 2 * A' + 1 := by
    have h := Int.card_fintype_Icc_of_le (a := -(A : ℤ)) (b := A) (by omega)
    omega
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact Nat.mul_le_mul hB (Nat.mul_le_mul_left 3
    ((Nat.pow_le_pow_left card s).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hs)))

end w439130.w966260.v534810.w191466
