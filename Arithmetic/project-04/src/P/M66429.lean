module
public import P.M39681
public import P.M18155
public import P.M58005
public import P.M78313
public import P.M77969
public import P.M86686

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private def w568066 (s : L ≃ₐ[ℚ] L) (a : F →+* L) (n : ℕ) : F →+* L :=
  ((s ^ n : L ≃ₐ[ℚ] L) : L →+* L).comp a

omit [NumberField F] in
private lemma w269356 (s : L ≃ₐ[ℚ] L) (a : F →+* L) : w568066 s a 0 = a := by
  ext x; simp [w568066]

omit [NumberField F] in
private lemma w560039 (s : L ≃ₐ[ℚ] L) (a : F →+* L) (n : ℕ) :
    (s : L →+* L).comp (w568066 s a n) = w568066 s a (n + 1) := by
  ext x; simp [w568066, pow_succ']

private lemma w484353 {d : ℕ} (hd : finrank ℚ F ≤ d) (s : L ≃ₐ[ℚ] L) (a : F →+* L) :
    ∃ m, 1 ≤ m ∧ m ≤ d ∧ w568066 s a m = a := by
  have key : ∀ i j : ℕ, i < j → w568066 s a i = w568066 s a j → w568066 s a (j - i) = a := by
    intro i j hij h
    ext x
    have hx := congrArg (fun g : F →+* L => g x) h
    simp only [w568066, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply] at hx ⊢
    rw [show j = i + (j - i) by omega, pow_add, AlgEquiv.mul_apply] at hx
    exact ((s ^ i).injective hx).symm
  have hcard : Fintype.card (F →+* L) < Fintype.card (Fin (d + 1)) := by
    rw [Fintype.card_fin, Fintype.card_eq_nat_card, Nat.card_congr (RingHom.equivRatAlgHom F L)]
    exact Nat.lt_succ_of_le ((card_algHom_le_finrank ℚ F L).trans hd)
  obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (d + 1) => w568066 s a i) hcard
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · exact ⟨j - i, by omega, by omega, key i j hlt h⟩
  · exact ⟨i - j, by omega, by omega, key j i hlt h.symm⟩

private lemma w250664 {w : HeightOneSpectrum (𝓞 L)} {s : L ≃ₐ[ℚ] L}
    (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) (n : ℕ) :
    ∀ x, w.valuation L x ≤ 1 → w.valuation L ((s ^ n) x - x) < 1 := by
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    have h1 := ih x hx
    have h2 : w.valuation L ((s ^ n) x) ≤ 1 := by
      rw [show (s ^ n) x = ((s ^ n) x - x) + x by ring]
      exact Valuation.map_add_le _ h1.le hx
    rw [show (s ^ (n + 1)) x - x = (s ((s ^ n) x) - (s ^ n) x) + ((s ^ n) x - x) by
      rw [pow_succ', AlgEquiv.mul_apply]; ring]
    exact Valuation.map_add_lt _ (hs _ h2) h1

private lemma w865542 {M : Type*} [Monoid M] (g : ℕ → M) (n : ℕ) :
    (List.ofFn fun i : Fin (n + 1) => g (n + 1 - 1 - i)).prod =
      g n * (List.ofFn fun i : Fin n => g (n - 1 - i)).prod := by
  have h : ∀ i : Fin n, n + 1 - 1 - ((i.succ : Fin (n + 1)) : ℕ) = n - 1 - i := fun i => by
    simp only [Fin.val_succ]; omega
  rw [List.ofFn_succ, List.prod_cons]
  congr 2
  exact List.ofFn_inj.mpr (funext fun i => congrArg g (h i))

private lemma w116704 (τ : ℍ) : w891620 1 τ τ := ⟨by simp, by simp⟩

private lemma w571767 {X : Matrix (Fin 2) (Fin 2) ℤ} (h0 : 0 < X.det) (hlt : X.det < p) :
    (X.map ((↑) : ℤ → ZMod p)).det ≠ 0 := by
  rw [show X.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix X from rfl,
    ← RingHom.map_det, eq_intCast, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hdvd
  have := Int.le_of_dvd h0 hdvd
  omega

theorem w792656 {B : ℕ → ℕ} (hB : w873721 B) (f : Frame W p L) (hΔ : W.Δ ≠ 0)
    (hj : w420111 W ≠ 0) (hj' : w420111 W ≠ 1728) (w672386 : w182528 W) {d : ℕ} (hd : finrank ℚ F ≤ d)
    (hp : 1000 ≤ p) (w386718 : 1000 * B (60 * d ^ 2) < p) (a b : F →+* L) {X₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (w640087 : w891620 X₀ (f.τ a) (f.τ b)) (hgen : ∀ X, w891620 X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀)
    (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L) (hw : w698702 w (6 * p : L) = 0)
    (w462557 : 0 ≤ w698702 w (a (w420111 W))) (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1)
    (hsab : (s : L →+* L).comp a = b) :
    ∃ m, 1 ≤ m ∧ m ≤ d ∧ w503992 (((X₀.map ((↑) : ℤ → ZMod p)).adjugate * f.S s a) ^ (6 * m)) := by
  set e := w568066 s a with he
  have e0 : e 0 = a := w269356 s a
  have w961045 : ∀ n, (s : L →+* L).comp (e n) = e (n + 1) := fun n => w560039 s a n
  have e1 : e 1 = b := by
    have h := w961045 0
    rw [e0, hsab] at h
    exact h.symm
  have w882862 : ∀ i, ∀ α : ℂ, (∀ ω ∈ (w177084 (f.τ (e i))).lattice, α * ω ∈ (w177084 (f.τ (e i))).lattice) →
      ∃ n : ℤ, α = n := fun i _ hα => w277540 f hΔ w672386 (e i) hα
  have w966771 : ∀ i, ∃ X, w891620 X (f.τ (e i)) (f.τ (e (i + 1))) := by
    intro i
    induction i with
    | zero => exact ⟨X₀, by rw [e0, zero_add, e1]; exact w640087⟩
    | succ i ih =>
      have h := w745399 f hΔ s _ _ ih
      rwa [w961045, w961045] at h
  choose G hG w132576 using fun i => w768920 (w882862 i) (w966771 i)
  let Z : ℕ → Matrix (Fin 2) (Fin 2) ℤ := fun i => if i = 0 then X₀ else G i
  have w512847 : ∀ i, w891620 (Z i) (f.τ (e i)) (f.τ (e (i + 1))) ∧
      ∀ X, w891620 X (f.τ (e i)) (f.τ (e (i + 1))) → ∃ k : ℤ, X = k • Z i := by
    intro i
    rcases eq_or_ne i 0 with rfl | hi
    · simp only [Z, ite_true, e0, zero_add, e1]
      exact ⟨w640087, hgen⟩
    · simp only [Z, hi, ite_false]
      exact ⟨hG i, w132576 i⟩
  let Y : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) := fun i => (Z i).map ((↑) : ℤ → ZMod p)
  let T : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) := fun i => f.S s (e i)
  have hY : ∀ i, (Y i).det ≠ 0 := by
    intro i
    have hle := w971976 hB f hΔ w672386 hd (e i) (e (i + 1)) (w512847 i).1 (w512847 i).2
    refine w571767 (w512847 i).1.1 ?_
    have : (B (60 * d ^ 2) : ℤ) < p := by exact_mod_cast (by omega : B (60 * d ^ 2) < p)
    omega
  have hT : ∀ i, (T i).det ≠ 0 := fun i => w497469 f s (e i)
  have w499321 : ∀ i, ∃ k : ℤ, T (i + 1) * Y i = (k : ZMod p) • (Y (i + 1) * T i) := by
    intro i
    have h1 := (w512847 (i + 1)).1
    have h2 := (w512847 (i + 1)).2
    rw [← w961045, ← w961045] at h1 h2
    obtain ⟨k, hk⟩ := w526476 f hΔ hj hj' hp s (e i) (e (i + 1)) (w512847 i).1 h2
    exact ⟨k, hk⟩
  choose k hk using w499321
  obtain ⟨m, hm1, w424745, hem⟩ := w484353 hd s a
  refine ⟨m, hm1, w424745, ?_⟩
  have w873329 : ∀ n, w891620 (List.ofFn fun i : Fin n => Z (n - 1 - i)).prod (f.τ (e 0)) (f.τ (e n)) := by
    intro n
    induction n with
    | zero => simpa using w116704 (f.τ (e 0))
    | succ n ih =>
      rw [w865542 Z n]
      exact w094877 ih (w512847 n).1
  have w728137 : w503992 (List.ofFn fun i : Fin m => Y (m - 1 - i)).prod := by
    have hc := w873329 m
    rw [show e m = e 0 from hem.trans e0.symm] at hc
    obtain ⟨c, hc⟩ := w090432 (w882862 0) hc
    refine ⟨(c : ZMod p), ?_⟩
    have w428092 : (List.ofFn fun i : Fin m => Y (m - 1 - i)).prod =
        (Int.castRingHom (ZMod p)).mapMatrix (List.ofFn fun i : Fin m => Z (m - 1 - i)).prod := by
      rw [map_list_prod, List.map_ofFn]
      rfl
    rw [w428092, hc, RingHom.mapMatrix_apply]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hS : ∀ n, 1 ≤ n → ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧
      f.S (s ^ n) a = ε • (List.ofFn fun i : Fin n => T (n - 1 - i)).prod := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨1, Or.inl rfl, by simp [T, e0]⟩
    | succ n hn ih =>
      obtain ⟨ε, hε, w930476⟩ := ih
      obtain ⟨δ, hδ, w386953⟩ := w865086 f hj hj' hp s (s ^ n) a
      refine ⟨δ * ε, ?_, ?_⟩
      · rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp
      · rw [pow_succ', w386953, w865542 T n, w930476, mul_smul_comm, smul_smul]
        rfl
  have hP : w503992 ((List.ofFn fun i : Fin m => T (m - 1 - i)).prod ^ 6) := by
    obtain ⟨ε, hε, w930476⟩ := hS m hm1
    have w708934 := w339773 f hp w (s ^ m) a hem hw w462557 (w250664 hs m)
    rw [w930476, smul_pow] at w708934
    rcases hε with rfl | rfl
    · simpa using w708934
    · simpa [show ((-1 : ZMod p)) ^ 6 = 1 by norm_num] using w708934
  have hrel : ∀ i, i + 1 < m → T (i + 1) * Y i = (k i : ZMod p) • (Y (i + 1) * T i) := fun i _ => hk i
  have := w234998 m T Y (fun i => (k i : ZMod p)) hT hY hrel w728137 hP
  simpa [Y, Z, T, e0] using this

end w387988.v622112
