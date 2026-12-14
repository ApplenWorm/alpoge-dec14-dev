module
public import P.M82133
public import P.M52599

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w080701
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W}
namespace w911996
variable (S : w911996 D)

def v532100 (γ : ℝ → ℝ≥0) (n : ℕ) (a : Fin n → ℝ≥0) : w583508 W n := fun E =>
  w381257 Finset.univ fun j : Fin n => a j • S.G γ n (j + 1) E

variable {γ γ' : ℝ → ℝ≥0} {n : ℕ} {lam : ℝ≥0} {E : w131897 → ZMod (p ^ n)}

theorem w039570 (γ : ℝ → ℝ≥0) (E : w131897 → ZMod (p ^ n)) : S.v532100 γ n 0 E = 0 :=
  w728385 fun _ _ => w903466.v720974 _

theorem w300993 (γ : ℝ → ℝ≥0) (t : ℝ≥0) (a : Fin n → ℝ≥0) (E : w131897 → ZMod (p ^ n)) :
    S.v532100 γ n (t • a) E = t • S.v532100 γ n a E := by
  rw [v532100, v532100, w024786]
  exact w660159 fun j _ => mul_smul _ _ _

theorem w182975 (hγ : w727035 p γ) {j : ℕ} (hj : j ≤ n) (E : w131897 → ZMod (p ^ n)) : Cone (S.w083519 n E) (S.G γ n j E) :=
  .gen (.inl ⟨γ, j, hγ, hj, rfl⟩)

theorem w172619 (hγ : w727035 p γ) (t : ℝ≥0) (j : Fin n) (E : w131897 → ZMod (p ^ n)) :
    Cone (S.w083519 n E) (t • S.G γ n (j + 1) E) := .smul t (S.w182975 hγ j.2 E)

theorem v857113 (E : w131897 → ZMod (p ^ n)) : Cone (S.w083519 n E) (w851296 W E) := .gen (.inr (.inr rfl))

variable [W.IsDense]

theorem w138903 (hγ : w727035 p γ) (hE : w369767 E) (a : Fin n → ℝ≥0) : Cone (S.w083519 n E) (S.v532100 γ n a E) :=
  (S.w152097 hE).1.w298875 fun j _ => S.w172619 hγ (a j) j E

theorem w952652 (hγ : w727035 p γ) (hE : w369767 E) (a b : Fin n → ℝ≥0) :
    S.v532100 γ n (a + b) E = S.v532100 γ n a E ⊞₂ S.v532100 γ n b E := by
  rw [v532100, v532100, v532100, ← (S.w152097 hE).1.w761187 (fun j _ => S.w172619 hγ (a j) j E)
    fun j _ => S.w172619 hγ (b j) j E]
  exact w660159 fun j _ => (w224828 _ _ _).symm

theorem w091168 (hγ : w727035 p γ) (hE : w369767 E) {a : Fin n → ℝ≥0} (j : Fin n) (ha : ∀ j' ≠ j, a j' = 0) :
    S.v532100 γ n a E = a j • S.G γ n (j + 1) E :=
  (S.w152097 hE).1.w191323 (Finset.mem_univ j) (S.w172619 hγ (a j) j E) fun j' _ e => by
    rw [ha j' e, w903466.v720974]

theorem w165454 (hγ : w727035 p γ) (hγ' : w727035 p γ') (hE : w369767 E) (a b : Fin n → ℝ≥0) :
    w530770 (S.v532100 γ n a E) (S.v532100 γ' n b E) =
      ∑ j : Fin n, ∑ j' : Fin n, (a j : ℝ) * ((min (j : ℕ) j' + 1) * w025060 p γ γ') * b j' := by
  rw [v532100, v532100, (S.w152097 hE).1.w456797 (fun j _ => S.w172619 hγ (a j) j E)
    fun j _ => S.w172619 hγ' (b j) j E]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [w126598, w659468, S.gram γ γ' n _ _ E hγ hγ' j.2 j'.2 hE, Nat.succ_min_succ]
  push_cast
  ring

theorem w276113 (hγ : w727035 p γ) (hE : w369767 E) (a : Fin n → ℝ≥0) :
    w530770 (S.v532100 γ n a E) (w851296 W E) = w075803.v296260 n (w254600 p γ) a := by
  rw [w044525, v532100, (S.w152097 hE).1.w667358 (S.v857113 E) fun j _ => S.w172619 hγ (a j) j E, w075803.v296260]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [w659468, S.w308441 hγ j.2 hE]
  push_cast
  ring

theorem w509068 (hγ : w727035 p γ) (a : Fin n → ℝ≥0) : w762319 (S.v532100 γ n a) where
  eqv g E hE := by
    rw [v532100, w093033]
    exact w660159 fun j _ => by rw [smul_comm, (S.w907751 hγ j.2).eqv g E hE]
  w252960 E hE := ((S.w152097 hE).2 _ (S.w138903 hγ hE a)).1

theorem w152463 (hγ : w727035 p γ) (a : Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : w369767 E) :
    S.v532100 γ n a (fun ω => β * E ω) = S.v532100 γ n a E :=
  w660159 fun j _ => by rw [S.w200134 hγ j.2 β hE]

private theorem w703333 {E E' : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.w083519 n E) x) (hx' : Cone (S.w083519 n E) x') (hy : Cone (S.w083519 n E') y)
    (hy' : Cone (S.w083519 n E') y') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := w250976.1 hE
  have sub := (S.w152097 h₁).2
  have sub' := (S.w152097 h₂).2
  exact (w986775 ind (sub _ hx).1 (sub _ hx').1 (sub _ (hx.box hx')).1 (sub _ hx).2 (sub _ hx').2
    (sub' _ hy).2 (sub' _ hy').2).2.2.symm

private theorem w806064 (hγ : w727035 p γ) {χ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : w695525.w681938 χ (S.v532100 γ n a) (S.v532100 γ n b)) (s' : w695525.w681938 χ (S.v532100 γ n a') (S.v532100 γ n b')) :
    w695525.w681938 χ (S.v532100 γ n (a + a')) (S.v532100 γ n (b + b')) := fun E E' hE => by
  have w745764 := w695525.w089268 hE χ
  obtain ⟨h₁, h₂, -⟩ := w250976.1 hE
  have h₃ := (w250976.1 w745764).1
  have m := fun {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) => S.w138903 hγ hE
  rw [S.w952652 hγ h₃, S.w952652 hγ h₁, S.w952652 hγ h₂, S.w703333 w745764 (m h₃ _) (m h₃ _) (m h₂ _) (m h₂ _),
    S.w703333 hE (m h₁ _) (m h₁ _) (m h₂ _) (m h₂ _), s E E' hE, s' E E' hE]

theorem w500999 (hγ : w727035 p γ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0} (hab : ∀ m, w075803.w499190 a m ≤ w075803.w499190 b m) :
    w695525.w681938 χ (S.v532100 γ n a) (S.v532100 γ n b) := by
  have single : ∀ (j : Fin n) t E, w369767 E →
      S.v532100 γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E = t • S.G γ n (j + 1) E :=
    fun j t E hE => by rw [S.w091168 hγ hE j fun _ e => by simp [e], Pi.single_eq_same]
  refine w695525.w576666 (ι := Unit) 0
    (P := fun A B => w695525.w681938 χ (S.v532100 γ n fun k => A ((), k)) (S.v532100 γ n fun k => B ((), k)))
    (fun A B A' B' s s' => S.w806064 hγ s s') (fun B E E' _ => ?_) (fun _ _ _ hj => absurd hj (Nat.not_lt_zero _))
    (fun _ j j' t hj => ?_) (A := fun q => a q.2) (B := fun q => b q.2) fun _ m => hab m
  · exact congrArg (· ⊞₂ _) ((S.w039570 γ _).trans (S.w039570 γ _).symm)
  · have gen := (S.sh γ n (j + 1) (j' + 1) 0 hγ j.2 j'.2 (by simpa using hj)).mul χ
    rw [Fin.val_zero, pow_zero, one_mul] at gen
    exact (gen.smul t).congr (single j t) (single j' t)

theorem w189196 (hγ : w727035 p γ) (le : ∀ μ, γ μ ≤ lam) (a : Fin n → ℝ≥0) :
    Le (S.v532100 γ n a) fun E => (lam * ∑ j, a j) • w851296 W E := by
  cases n with
  | zero => exact fun E E' _ => by simp [v532100]
  | succ m =>
    have top : w695525.w681938 1 (S.v532100 γ (m + 1) a) fun E => (∑ j, a j) • S.G γ (m + 1) (m + 1) E := by
      refine (S.w500999 hγ 1 (b := Pi.single (Fin.last m) (∑ j, a j)) fun k => ?_).congr (fun _ _ => rfl)
        fun E hE => by rw [S.w091168 hγ hE (Fin.last m) fun _ e => by simp [e], Pi.single_eq_same, Fin.val_last]
      refine le_of_le_of_eq ?_ (Finset.sum_eq_single (Fin.last m) (fun j _ e => by simp [e]) (by simp)).symm
      rw [Pi.single_eq_same, Fin.val_last]
      split_ifs with hk
      · exact Finset.sum_le_sum fun j _ => by split_ifs <;> simp
      · exact (Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hk (h.trans j.is_le)).le
    have w228972 := S.w907751 hγ (le_refl (m + 1))
    have mid : w762319 fun E => (∑ j, a j) • S.G γ (m + 1) (m + 1) E :=
      ⟨fun g E hE => by rw [smul_comm, w228972.eqv g E hE], fun E hE => (w228972.w252960 E hE).smul _⟩
    have last := (S.w862361 hγ le (le_refl (m + 1))).smul (∑ j, a j)
    simp only [smul_smul, mul_comm (∑ j, a j)] at last
    exact (w695525.w860638.1 top).trans (S.w509068 hγ a).eqv mid
      (fun g E hE => by rw [smul_comm, w401404 g E hE]) last

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem w902644 (hγ : w727035 p γ) (j i : ℕ) : w485894 p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, w695525.w766684]

include S in
private theorem w335412 (hγ : w727035 p γ) (hE : w369767 E) {j j' : ℕ} (hj : j ≤ n) :
    w530770 (w901719 D n (low γ j) E) (w901719 D n (low γ j') E) = (min j j' : ℕ) * w025060 p γ γ := by
  rw [(w625531 (w902644 hγ j) (w902644 hγ j') 1 hE).2.2, D.w288990 (le_trans (by norm_num) S.w868376),
    ← Finset.sum_subset (Finset.range_mono ((min_le_left j j').trans hj)) fun i _ hi => by
      rcases min_le_iff.1 (not_lt.1 (Finset.mem_range.not.1 hi)) with h | h <;> simp [low, h.not_gt],
    Finset.sum_congr rfl (g := fun _ => w025060 p γ γ) fun i hi => by
      obtain ⟨h, h'⟩ := lt_min_iff.1 (Finset.mem_range.1 hi)
      simp [low, h, h', w025060]]
  simp

theorem w094655 (hγ : w727035 p γ) (hE : w369767 E) (a : Fin n → ℝ≥0) :
    ∃ δ : ℕ → ℝ → ℝ≥0, (∀ i, w485894 p (δ i)) ∧ w623087 (w532075 W n E) (S.v532100 γ n a E) (w901719 D n δ E) := by
  obtain ⟨E', -, ind⟩ := w264918 Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.w503276 ind.symm
  obtain ⟨w224517, -, -, w990904, -⟩ := w802348 (D := D) hE hB
  have G : w941028 (w532075 W n E) (w735784 W n B E) (w695525.w604208 D E)
      fun x y => ∃ j ≤ n, x = S.G γ n j E ∧ y = w901719 D n (low γ j) E := by
    refine ⟨w224517, w695525.w770315 hE, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact w990904 δ hδ
    · rintro _ _ ⟨j, -, -, rfl⟩
      exact ⟨_, w902644 hγ j, rfl⟩
    · rintro _ _ ⟨j, hj, rfl, rfl⟩
      exact S.w723925 hγ hj hE
    · rintro _ _ _ _ ⟨j, hj, rfl, rfl⟩ ⟨j', hj', rfl, rfl⟩
      rw [S.w335412 hγ hE hj, S.gram γ γ n j j' E hγ hγ hj hj' hE]
  have span : Span _ (S.v532100 γ n a E) _ :=
    Span.w381257 fun (j : Fin n) _ => .smul (a j) (.gen (S := fun x y =>
      ∃ j ≤ n, x = S.G γ n j E ∧ y = w901719 D n (low γ j) E) ⟨j + 1, j.2, rfl, rfl⟩)
  obtain ⟨δ, hδ, e⟩ := G.w119062 span
  exact ⟨δ, hδ, e ▸ G.w882150 span⟩

end w911996
end w357961.w560388
