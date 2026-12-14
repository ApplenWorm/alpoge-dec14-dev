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
  w728385 fun _ _ => w903466.zero_smul' _

theorem w300993 (γ : ℝ → ℝ≥0) (t : ℝ≥0) (a : Fin n → ℝ≥0) (E : w131897 → ZMod (p ^ n)) :
    S.v532100 γ n (t • a) E = t • S.v532100 γ n a E := by
  rw [v532100, v532100, w024786]
  exact w660159 fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]

theorem w182975 (hγ : w727035 p γ) {j : ℕ} (hj : j ≤ n) (E : w131897 → ZMod (p ^ n)) :
    Cone (S.w083519 n E) (S.G γ n j E) :=
  .gen (.inl ⟨γ, j, hγ, hj, rfl⟩)

theorem w172619 (hγ : w727035 p γ) (t : ℝ≥0) (j : Fin n) (E : w131897 → ZMod (p ^ n)) :
    Cone (S.w083519 n E) (t • S.G γ n (j + 1) E) :=
  .smul t (S.w182975 hγ j.2 E)

theorem v857113 (E : w131897 → ZMod (p ^ n)) : Cone (S.w083519 n E) (w851296 W E) :=
  .gen (.inr (.inr rfl))

variable [W.IsDense]

theorem w138903 (hγ : w727035 p γ) (hE : w369767 E) (a : Fin n → ℝ≥0) :
    Cone (S.w083519 n E) (S.v532100 γ n a E) :=
  (S.w152097 hE).1.w298875 fun j _ => S.w172619 hγ (a j) j E

theorem w952652 (hγ : w727035 p γ) (hE : w369767 E) (a b : Fin n → ℝ≥0) :
    S.v532100 γ n (a + b) E = S.v532100 γ n a E ⊞₂ S.v532100 γ n b E := by
  have flat := (S.w152097 (n := n) hE).1
  have m := fun c j => S.w172619 hγ c j E
  rw [v532100, v532100, v532100, ← flat.w761187 (fun j _ => m (a j) j) fun j _ => m (b j) j]
  refine w660159 fun j _ => flat.ext (m _ j) (flat.box _ (m _ j) _ (m _ j)) fun z hz => ?_
  rw [flat.add _ (m _ j) _ (m _ j) z hz, w659468, w659468, w659468, Pi.add_apply,
    NNReal.coe_add, add_mul]

theorem w091168 (hγ : w727035 p γ) (hE : w369767 E) {a : Fin n → ℝ≥0} (j : Fin n)
    (ha : ∀ j' ≠ j, a j' = 0) : S.v532100 γ n a E = a j • S.G γ n (j + 1) E :=
  (S.w152097 hE).1.w191323 (Finset.mem_univ j) (S.w172619 hγ _ j E) fun j' _ e => by
    rw [ha j' e, w903466.zero_smul']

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
  rw [w044525, v532100, (S.w152097 hE).1.w667358 (S.v857113 E) fun j _ => S.w172619 hγ (a j) j E,
    w075803.v296260]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [w659468, S.w308441 hγ j.2 hE]
  push_cast
  ring

theorem w509068 (hγ : w727035 p γ) (a : Fin n → ℝ≥0) : w762319 (S.v532100 γ n a) where
  eqv g E hE := by
    rw [v532100, v532100, w093033]
    exact w660159 fun j _ => ((S.w907751 hγ j.2).eqv.smul (a j)) g E hE
  w252960 E hE := ((S.w152097 hE).2 _ (S.w138903 hγ hE a)).1

theorem w152463 (hγ : w727035 p γ) (a : Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : w369767 E) :
    S.v532100 γ n a (fun ω => β * E ω) = S.v532100 γ n a E := by
  simp only [v532100]
  exact w660159 fun j _ => by rw [S.w200134 hγ j.2 β hE]

private theorem w703333 {E E' : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.w083519 n E) x) (hx' : Cone (S.w083519 n E) x') (hy : Cone (S.w083519 n E') y)
    (hy' : Cone (S.w083519 n E') y') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := w250976.1 hE
  have c := (S.w152097 h₁).2
  have c' := (S.w152097 h₂).2
  exact (w986775 ind (c x hx).1 (c x' hx').1 (c _ (hx.box hx')).1 (c x hx).2 (c x' hx').2
    (c' y hy).2 (c' y' hy').2).2.2.symm

private theorem w806064 (hγ : w727035 p γ) {χ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : w695525.w681938 χ (S.v532100 γ n a) (S.v532100 γ n b))
    (s' : w695525.w681938 χ (S.v532100 γ n a') (S.v532100 γ n b')) :
    w695525.w681938 χ (S.v532100 γ n (a + a')) (S.v532100 γ n (b + b')) := fun E E' hE => by
  obtain ⟨h₁, h₂, -⟩ := w250976.1 hE
  have hs := w695525.w089268 hE χ
  have h₃ := (w250976.1 hs).1
  have m := fun {E : w131897 → ZMod (p ^ n)} (h : w369767 E) => S.w138903 hγ h
  rw [S.w952652 hγ h₃ a a', S.w952652 hγ h₂ b b', S.w952652 hγ h₁ a a',
    S.w703333 hs (m h₃ a) (m h₃ a') (m h₂ b) (m h₂ b'),
    S.w703333 hE (m h₁ a) (m h₁ a') (m h₂ b) (m h₂ b'),
    s E E' hE, s' E E' hE]

theorem w500999 (hγ : w727035 p γ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0}
    (hab : ∀ m, w075803.w499190 a m ≤ w075803.w499190 b m) :
    w695525.w681938 χ (S.v532100 γ n a) (S.v532100 γ n b) := by
  classical
  let P := fun (A B : Unit × Fin n → ℝ≥0) =>
    w695525.w681938 χ (S.v532100 γ n fun j => A ((), j)) (S.v532100 γ n fun j => B ((), j))
  have one : ∀ (j : Fin n) (t : ℝ≥0) E, w369767 E →
      S.v532100 γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E =
        t • S.G γ n (j + 1) E :=
    fun j t E hE => by
      rw [S.w091168 hγ hE j fun k hk =>
          Pi.single_eq_of_ne (fun e => hk (congrArg Prod.snd e)) _,
        Pi.single_eq_same]
  exact w695525.w576666 (P := P) 0 (A := fun q => a q.2) (B := fun q => b q.2)
    (fun _ _ _ _ s s' => S.w806064 hγ s s')
    (fun B E E' _ => by
      change S.v532100 γ n 0 _ ⊞₂ _ = S.v532100 γ n 0 _ ⊞₂ _
      rw [S.w039570, S.w039570])
    (fun _ _ _ h => absurd h (Nat.not_lt_zero _))
    (fun _ j j' t h => by
      simpa using (((S.sh γ n (j + 1) (j' + 1) 0 hγ j.2 j'.2 (by simp; omega)).mul χ).smul t).congr
        (one j t) (one j' t))
    fun _ m => hab m

theorem w189196 (hγ : w727035 p γ) (le : ∀ μ, γ μ ≤ lam) (a : Fin n → ℝ≥0) :
    Le (S.v532100 γ n a) fun E => (lam * ∑ j, a j) • w851296 W E := by
  classical
  rcases n with _ | n
  · intro E E' _
    rw [Subsingleton.elim a 0, S.w039570, S.w039570]
  set c := ∑ j, a j
  let b : Fin (n + 1) → ℝ≥0 := Pi.single (Fin.last n) c
  have hab : ∀ m, w075803.w499190 a m ≤ w075803.w499190 b m := fun m => by
    unfold w075803.w499190
    rcases le_or_gt m n with hm | hm
    · rw [Finset.sum_eq_single (f := fun j : Fin (n + 1) => if m ≤ (j : ℕ) then b j else 0)
        (Fin.last n)
        (fun j _ hj => by simp [b, Pi.single_eq_of_ne hj]) (by simp)]
      simpa [b, hm] using Finset.sum_le_sum fun j _ => (by split_ifs <;> simp : _ ≤ a j)
    · exact (Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 fun h => absurd h (by omega)).trans_le
        zero_le
  have le₁ : Le (S.v532100 γ (n + 1) a) fun E => c • S.G γ (n + 1) (n + 1) E :=
    w695525.w860638.1 ((S.w500999 hγ 1 hab).congr (fun _ _ => rfl) fun E hE => by
      rw [S.w091168 hγ hE (Fin.last n) fun j hj => Pi.single_eq_of_ne hj _]
      simp [b])
  have w228972 : w762319 fun E => c • S.G γ (n + 1) (n + 1) E :=
    ⟨(S.w907751 hγ le_rfl).eqv.smul c,
      fun E hE => ((S.w152097 hE).2 _ (.smul c (S.w182975 hγ le_rfl E))).1⟩
  have hz : (fun E : w131897 → ZMod (p ^ (n + 1)) => (lam * c) • w851296 W E) = fun E => c • lam • w851296 W E :=
    funext fun E => by rw [mul_comm, mul_smul]
  rw [hz]
  exact w080701.Le.trans (S.w509068 hγ a).eqv w228972 ((w401404.smul lam).smul c) le₁
    (w695525.w860638.1 ((w695525.w860638.2 (S.w862361 hγ le le_rfl)).smul c))

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem w902644 (hγ : w727035 p γ) (j i : ℕ) : w485894 p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, w727035.v665726.1]

theorem w094655 (hγ : w727035 p γ) (hE : w369767 E) (a : Fin n → ℝ≥0) :
    ∃ δ : ℕ → ℝ → ℝ≥0, (∀ i, w485894 p (δ i)) ∧
      w623087 (w532075 W n E) (S.v532100 γ n a E) (w901719 D n δ E) := by
  let R := fun x y : W.M.F => ∃ j ≤ n, x = S.G γ n j E ∧ y = w901719 D n (low γ j) E
  obtain ⟨E', -, ind⟩ := w264918 Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.w503276 ind.symm
  obtain ⟨w224517, -, -, w990904, -⟩ := w802348 (D := D) hE hB
  have G : w941028 (w532075 W n E) (w735784 W n B E) (w695525.w604208 D E) R := by
    refine ⟨w224517, w695525.w770315 hE, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact w990904 δ hδ
    · rintro x y ⟨j, -, -, rfl⟩
      exact ⟨_, w902644 hγ j, rfl⟩
    · rintro x y ⟨j, hj, rfl, rfl⟩
      exact S.w723925 hγ hj hE
    · rintro x y x' y' ⟨j, hj, rfl, rfl⟩ ⟨j', hj', rfl, rfl⟩
      have term : ∀ i, ∫ μ, (low γ j i μ * low γ j' i μ : ℝ) ∂w099946 p =
          if i < min j j' then w025060 p γ γ else 0 := fun i => by
        by_cases h : i < j <;> by_cases h' : i < j' <;> simp [low, h, h', w025060, lt_min_iff]
      rw [(w625531 (w902644 hγ j) (w902644 hγ j') 1 hE).2.2,
        D.w288990 (by have := S.w868376; omega),
        Finset.sum_congr rfl fun i _ => term i,
        ← Finset.sum_subset (Finset.range_mono ((min_le_left j j').trans hj)) fun i _ hi =>
          ite_eq_right (Finset.mem_range.not.1 hi),
        Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.1 hi), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, S.gram γ γ n j j' E hγ hγ hj hj' hE]
  have span : Span R (S.v532100 γ n a E)
      (w381257 Finset.univ fun j : Fin n => a j • w901719 D n (low γ (j + 1)) E) :=
    Span.w381257 fun j _ => .smul _ (.gen ⟨j + 1, j.2, rfl, rfl⟩)
  obtain ⟨δ, hδ, e⟩ := G.w119062 span
  exact ⟨δ, hδ, e ▸ G.w882150 span⟩

end w911996
end w357961.w560388
