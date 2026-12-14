import P.M20112
import P.M01388
import P.M44555

namespace w595962

open w807688 Height Module NumberField

def w870981 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g k N n : ℕ) : ℕ :=
  let d := w849611 g k N n
  let c := w456526 e C g k N (w149822 g N) d * (n + 1)
  (c + (1 + c) * w179047 g N d (1 + c * 2 + 4 ^ g * d) ^ 2 + 1) * d

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {g k N n c c' : ℕ} {p : ℤ → Prop}

theorem w573386.mono (h : w573386 g k N n c p) (hc : c ≤ c') : w573386 g k N n c' p :=
  fun K _ A σ m X P z η a b d f q => by
    obtain ⟨L, f₁, f₂, i, y, r, deg, le⟩ := h K A σ m X P z η a b d f q
    have : 0 < c * η := by linarith [logHeight_nonneg y]
    exact ⟨L, f₁, f₂, i, y, r, deg.trans hc, le.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hc)
      (pos_of_mul_pos_right this c.cast_nonneg).le)⟩

theorem w577018 (level : w342026 g N) (h : ∀ (K : w870640) [NumberField K] (L : Type) [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (o : w867674 g N L) η, finrank ℚ L ≤ w849611 g k N n →
      p (discr K) → o.w914227 η → (∀ e C c, w313156.w299671 e C → w545929 g N c → logHeight (o.y 0) ≤
        w456526 e C g k N c (w849611 g k N n) * (η + 1 + Real.log |(discr K : ℝ)|)) →
      1 + logHeight (o.y 0) ≤ c * η) : w573386 g k N n ((c + 1) * w849611 g k N n) p := by
  intro K _ A σ m X P z η hK hp dense hz w127987
  have N₀ : N ≠ 0 := (lt_of_lt_of_le (by unfold w493923; positivity) level.2.1).ne'
  have even : Even N := even_iff_two_dvd.2 (.trans (by decide) level.2.2)
  obtain ⟨L, f₁, f₂, _, _, Y, deg, w976298, -, rfl⟩ := X.w813160 N₀ (.trans (by decide) level.2.2) hK dense hz
  obtain ⟨o, D, e₁, e₂, -, w072617, value, w382262⟩ := Y.w340027 N₀ even
  replace w072617 := w072617 η w127987
  have w009972 : 0 ≤ η := nonneg_of_mul_nonneg_right w072617.v479103 (Nat.cast_pos.2 finrank_pos)
  refine ⟨L, f₁, f₂, o.i, o.y 0, by rw [← w976298, ← e₁, ← o.w492769]; exact o.w799957 0,
    deg.trans (Nat.le_mul_of_pos_left _ c.succ_pos), (h K L o _ deg hp w072617 fun e C c w290733 w464261 =>
      o.w359566 w290733 w464261 N₀ even Y.ne_zero deg e₁ e₂ D value w382262 w072617).trans ?_⟩
  rw [Nat.cast_mul, ← mul_assoc]
  gcongr
  · exact c.le_succ
  · exact (Nat.le_mul_of_pos_left _ finrank_pos).trans ((finrank_mul_finrank ℚ K L).trans_le deg)

theorem w176511 (w290733 : w313156.w299671 e C) (level : w342026 g N) (k n : ℕ) :
    w573386 g k N n (w870981 e C g k N n) (·.natAbs ≤ n) :=
  w577018 level fun K _ L _ _ _ _ o η deg hp w072617 h => w072617.w325956 level.1
    (lt_of_lt_of_le (by unfold w493923; positivity) level.2.1).ne'
    (even_iff_two_dvd.2 (.trans (by decide) level.2.2)) deg
    ((h e C _ w290733 (w703340 level.2.1 (.trans (by decide) level.2.2))).trans (by
      have : Real.log |(discr K : ℝ)| ≤ n := (Real.log_le_self (abs_nonneg _)).trans (by
        rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact Nat.cast_le.2 hp)
      rw [Nat.cast_mul, mul_assoc, Nat.cast_succ]
      gcongr
      nlinarith [mul_nonneg n.cast_nonneg w072617.v479103]))

open w277889 in
private theorem w145441 : Computable₂ w149822 := by
  have h₁ : Computable w697047 := by
    unfold w697047
    fun_prop
  have h₂ : ∀ g N : ℕ × ℕ → ℕ, Computable g → Computable N →
      Computable fun p => w563413 (g p) (N p) := fun g N _ _ => by
    have add := fun {u v : ℕ × ℕ → ℕ} (hu : Computable u) (w573381 : Computable v) =>
      show Computable fun p => u p + v p by fun_prop
    unfold w563413
    generalize w697047 = R at h₁
    refine add (add (add (add (add ?_ ?_) ?_) ?_) ?_) ?_ <;> fun_prop
  have h₃ : ∀ A g : ℕ × ℕ → ℕ, Computable A → Computable g →
      Computable fun p => w421983 (A p) 8 (4 * (g p + 1)) (4 ^ g p) := fun A g _ _ => by
    unfold w421983
    fun_prop
  exact w993052.comp (h₃ _ _ (h₂ _ _ .fst .snd) .fst)

attribute [local irreducible] Computable in
theorem w496988 (he : Computable e) (hC : Computable₂ C) {α : Type} [Primcodable α] {g k N t : α → ℕ}
    (hg : Computable g) (hk : Computable k) (hN : Computable N) (ht : Computable t) :
    Computable fun x => w870981 e C (g x) (k x) (N x) (t x) := by
  have name {f : α → ℕ} (h : Computable f) : ∃ u : α → ℕ, Computable u ∧ ∀ x, f x = u x := ⟨f, h, fun _ => rfl⟩
  obtain ⟨d, hd, w644468⟩ := name (f := fun x => w849611 (g x) (k x) (N x) (t x))
    (by unfold w849611; fun_prop)
  obtain ⟨n, hn, en⟩ := name (f := fun x => w311484 (g x) (k x) (N x) (d x))
    (by unfold w311484 w100696; fun_prop)
  obtain ⟨s, hs, w410163⟩ := name (f := fun x => w695650 (n x)) (by unfold w695650; fun_prop)
  obtain ⟨b, hb, w779527⟩ := name (f := fun x => w987445 e (n x) (s x * d x + 1))
    ((w974679.w931091 he).comp (by fun_prop))
  obtain ⟨u, hu, w012213⟩ := name (f := fun x => ∑ t ∈ Finset.range (d x + 1), ∑ m ∈ Finset.range (b x), C m t)
    (show Computable fun x => ((List.range (d x + 1)).map fun t => ((List.range (b x)).map (C · t)).sum).sum from
      w823596.w686899.w980339 (w823596.w686899.map (by fun_prop) (w823596.w686899.w980339 (w823596.w686899.map (w823596.w686899.v377363 (hb.comp .fst))
        (hC.comp .snd (Computable.snd.comp .fst))))))
  obtain ⟨w, hw, w784294⟩ := name (w145441.comp hg hN)
  obtain ⟨m, hm, em⟩ := name (f := fun x => v880516 (g x) (2 * k x) ((b x + n x * n x) * (d x * N x ^ 2)))
    (by unfold v880516; fun_prop)
  obtain ⟨c, hc, w382967⟩ := name (f := fun x => w456526 e C (g x) (k x) (N x) (w x) (d x) * (t x + 1)) (by
    simp only [w456526, w844163, w119604, w931695, en, w410163, w779527, w012213, em]
    fun_prop)
  obtain ⟨z, hz, w337609⟩ := name (w823596.w686899.w980339 (w823596.w686899.map (w935250.comp
    (g := fun x => 3 ^ (1 + c x * 2 + 4 ^ g x * d x + d x)) (by fun_prop)) (h := fun _ => List.length)
      (Computable.list_length.comp .snd)))
  simp only [w870981, w179047, v880516, w644468, w784294, w382967, w337609]
  fun_prop

theorem w036720 : w699907 := by
  refine ⟨fun ⟨_, _, h⟩ g k N n level => ⟨_, w176511 h level k n⟩, fun ⟨e, C, he, hC, h⟩ => ?_,
    fun h g k N d level => ?_⟩
  · have sum {α : Type} [Primcodable α] {f : α × ℕ → ℕ} {t : α → ℕ} (hf : Computable f) (ht : Computable t) :
        Computable fun x => ((List.range (t x + 1)).map fun i => f (x, i)).sum :=
      w823596.w686899.w980339 (w823596.w686899.map (by fun_prop) hf)
    refine ⟨_, sum (sum (sum (w496988 he hC (g := (·.1.1.2)) (k := (·.1.2)) (t := (·.1.1.1))
      (by fun_prop) (by fun_prop) .snd (by fun_prop)) (Computable.fst.comp .fst)) .fst) .id,
      fun g k N n le level => (w176511 h level k n).mono ?_⟩
    refine le_trans ?_ (w312143 _ (show g ≤ n by omega))
    refine le_trans ?_ (w312143 _ (show k ≤ n by omega))
    exact w312143 (w870981 e C g k · n) (show N ≤ n by omega)
  · obtain ⟨c, hc⟩ := (w234097 g N _ level.1 level.2.1 (.trans (by decide) level.2.2)).1 h
    exact ⟨_, w577018 level fun _ _ L _ _ _ _ o η deg _ w072617 _ => hc L o η deg trivial w072617⟩

end w595962
