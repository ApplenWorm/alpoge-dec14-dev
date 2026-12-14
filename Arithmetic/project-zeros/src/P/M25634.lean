module

public import P.M85473
public import P.M91504
public import P.M77904
public import P.M86660
public import P.M11702
public import P.M43692
public import P.M00967
public import P.M48772

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w958371
variable {E : w541013 L} (F : E.w958371)

theorem w898228 : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.w132638
  have hi := F.w431157
  have hq : 1 ≤ (E.w646443 - 1 - F.i) / E.m₁ := (Nat.one_le_div_iff hm).2 (by omega)
  show F.i < F.i + (E.w646443 - 1 - F.i) / E.m₁ * E.m₁
  have : 0 < (E.w646443 - 1 - F.i) / E.m₁ * E.m₁ := Nat.mul_pos (by omega) hm
  omega

theorem w722946 : (0 : ℝ) < E.A := by
  have hβ := E.g.w751549
  have w512847 : (0 : ℝ) < E.Z := by linarith [E.w472339]
  show (0 : ℝ) < ((E.g.β * E.Z).toNNReal : ℝ)
  rw [Real.coe_toNNReal _ (mul_pos hβ w512847).le]
  exact mul_pos hβ w512847

theorem w844991 : E.w323743 F.m F.y F.q :=
  ⟨F.w562341, F.m_le_n, F.w032480, w481474.w680212 E (fun τ j => by
    unfold w637528; split_ifs <;> [exact F.w079639.trans F.r_le; exact Nat.zero_le _]), F.adm⟩

theorem w026731 : E.w323743 F.m F.s F.q :=
  ⟨F.w562341, F.m_le_n, F.w032480, w481474.w680212 E (fun τ j => by
    have h := F.w898228
    simp only [w637528, Pi.add_apply]
    split_ifs with h1 h2 h2
    · exact absurd (h1.2.symm.trans h2.2) (by omega)
    · simpa using F.w079639.trans F.r_le
    · simpa using F.r_le
    · simp), F.adm⟩

theorem w187452 : E.w323743 F.m F.w456816 F.q := by
  refine ⟨F.w562341, F.m_le_n, F.w032480, w777362.w528179.w958108 E ?_ ?_ ?_, F.adm⟩
  · intro τ j k
    unfold w807316
    split_ifs
    · have hA : (0 : ℝ) < E.A := w722946
      refine Real.toNNReal_le_one.2 ?_
      exact (div_le_one hA).2 (F.w364546 k)
    · exact zero_le_one
  · intro τ j k
    unfold w807316
    split_ifs with h1 h2 h2
    · exact Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (F.w208730 (Nat.le_succ k)) w722946.le)
    · exact absurd ⟨h1.1, by omega⟩ h2
    · exact bot_le
    · exact le_rfl
  · intro τ j k hk
    unfold w807316
    have := F.r_le
    exact if_neg fun h => absurd h.2 (by omega)

theorem w870947 : 1 ≤ E.Υ := by
  have h5 := E.w982104
  have hP : 0 < E.P := by unfold w541013.P; omega
  exact Nat.one_le_pow _ _ hP

theorem w364120 : F.q ≤ E.top := by
  rcases F.side.2.2 with h | h
  · exact le_trans (Nat.le_mul_of_pos_right _ (w870947 (E := E))) h
  · exact h.le

theorem w521807 : E.v886155 F.m 0 F.q₁ := by
  have hU := w870947 (E := E)
  have h4 := F.side.1
  have w368823 := F.side.2.1
  have w339513 : E.Υ ^ 3 ≤ F.q₁ := by
    rw [F.q₁_eq, Nat.le_div_iff_mul_le (by omega)]
    calc E.Υ ^ 3 * E.Υ = 1 * E.Υ ^ 4 := by ring
      _ ≤ E.P ^ (2 * F.r) * E.Υ ^ 4 := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by
          have h5 := E.w982104; unfold w541013.P; omega))
      _ ≤ F.q := w368823
  refine ⟨?_, ?_, Or.inl ?_⟩
  · have hlt : F.q < (F.q₁ + 1) * E.Υ := by
      rw [F.q₁_eq, add_mul, one_mul]; exact Nat.lt_div_mul_add (by omega)
    have w299194 : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * (E.Υ : ℝ) := by exact_mod_cast hlt
    have w681700 : ((E.Υ : ℝ)) ^ 3 ≤ (F.q₁ : ℝ) := by exact_mod_cast w339513
    have w417225 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast hU
    set u := E.sc.Y ^ F.m
    set U : ℝ := (E.Υ : ℝ)
    rcases le_or_gt (u * U ^ 2) 1 with h1 | h1
    · nlinarith [pow_le_pow_left₀ zero_le_one w417225 3]
    · rcases Nat.eq_or_lt_of_le hU with w721042 | w315701
      · have hq : F.q₁ = F.q := by rw [F.q₁_eq, ← w721042, Nat.div_one]
        have : U = 1 := by simp [U, ← w721042]
        rw [hq, this]; rw [this] at h4; simpa using h4
      · have w883629 : 2 ≤ E.Υ := w315701
        have w191882 : (2 : ℝ) ≤ U := by show (2 : ℝ) ≤ (E.Υ : ℝ); exact_mod_cast w883629
        have hu : 0 < u * U ^ 2 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left w191882 hu.le]
  · rw [pow_zero, one_mul]
    exact le_trans (Nat.pow_le_pow_right (by omega) (by norm_num)) w339513
  · rw [F.q₁_eq]; exact (Nat.div_mul_le_self _ _).trans F.w364120

theorem w722937 : F.q₁ ≤ E.top := by
  rw [F.q₁_eq]; exact (Nat.div_le_self _ _).trans F.w364120

end w958371

section
open w958371

theorem w801637 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371,
    (F.M : ℝ) ≤ E.Z ^ κ →
      E.S.b F.Y (E.w306712 F.p) - E.S.b F.w660904 (E.w306712 F.p) ≤
        E.S.b F.w362432 (E.w306712 (E.ℛ.w293067 F.w456816 F.q F.X)) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c1, h1⟩ := w033484 (L := L) κ
  obtain ⟨c2, h2⟩ := w621177.w141112 (L := L)
  refine ⟨max (max c1 c2) (k + 2), fun E hE F hM => ?_⟩
  have w400209 : E.v364617 c1 := hE.mono (by omega)
  have w238992 : E.v364617 c2 := hE.mono (by omega)
  have hy₁ : E.w323743 F.m F.y F.q₁ := h2 E w238992 F.m 0 F.q F.q₁ F.y F.w844991 F.w521807 F.w722937
  have hs₁ : E.w323743 F.m F.s F.q₁ := h2 E w238992 F.m 0 F.q F.q₁ F.s F.w026731 F.w521807 F.w722937
  obtain ⟨hX, hXs, -⟩ := (w250976 (E := F.X) (E' := fun ω k => F.w220291 k ω)).1 F.w405995
  obtain ⟨w123109, -⟩ := (w834876 (E := F.w220291)).1 hXs
  have w050328 : ∀ {a : w354910 L} {q : ℕ}, E.w323743 F.m a q → w733139 E.w E.sc E.w229224 E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.w654594, E.w989337, h.2.2.2.1⟩
  have w740289 : ∀ a : w354910 L, E.w323743 F.m a F.q₁ →
      v721114 E.w.toExt E.sc.T (w381257 Finset.univ fun j => E.ℛ.w293067 a F.q₁ (F.w220291 j)) := by
    intro a ha
    have w019127 : (0 : ℝ) ≤ E.Z ^ κ := pow_nonneg (by linarith [E.w472339]) _
    have := (h1 E w400209 (ν := Fin F.M) (μ := Empty) F.m (fun _ => a) (fun _ => F.q₁) F.w220291 (fun _ => Unit)
      (fun _ _ => ()) (fun _ => 1) (fun _ => 1) (by simpa using hM) (by simpa using w019127) (fun _ => ha) w123109
      (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)).1
    simpa [Finset.univ_eq_empty, w883580.Field.v690086.w003011.w738663.w698673.w404798, one_smul] using this
  have hfix : ∀ a : w354910 L, E.w323743 F.m a F.q₁ →
      v050344 (fun ω j => F.w220291 j ω) (w381257 Finset.univ fun j => E.ℛ.w293067 a F.q₁ (F.w220291 j)) := fun a ha =>
    v476373.w185167 hXs _ (fun j => E.ℛ.w252960 (F.w220291 j) (w050328 ha) ha.2.2.2.2 (w123109 j))
      (fun j => E.ℛ.fix (F.w220291 j) (w050328 ha) ha.2.2.2.2 (w123109 j))
  have hmem : (F.w362432, E.ℛ.w293067 F.w456816 F.q F.X) ∈ w156205 E.ℛ E.g :=
    ⟨F.m, F.q, inferInstance, F.y, F.w456816, F.X, F.w562341, F.m_le_n, F.w844991.2.2.2.1, F.w187452.2.2.2.1, F.adm, hX,
      rfl⟩
  have hap : w355524 E.w.tov166225.toExt {F.w362432, E.ℛ.w293067 F.w456816 F.q F.X}
      {F.w660904, w381257 Finset.univ fun j => E.ℛ.w293067 F.s F.q₁ (F.w220291 j)} := by
    refine w379801.w640158 F.w405995 ?_ ?_
    · intro y hy
      rcases hy with rfl | hy
      · exact E.ℛ.fix F.X (w050328 F.w844991) F.adm hX
      · rw [Set.mem_singleton_iff.1 hy]; exact E.ℛ.fix F.X (w050328 F.w187452) F.adm hX
    · intro z hz
      rcases hz with rfl | hz
      · exact hfix F.y hy₁
      · rw [Set.mem_singleton_iff.1 hz]; exact hfix F.s hs₁
  have key : E.S.b F.Y (E.w306712 F.p) ≤ E.S.b F.w362432 (E.w306712 (E.ℛ.w293067 F.w456816 F.q F.X)) +
      E.S.b F.w660904 (E.w306712 F.p) + E.A * E.γ :=
    E.indep.sub _ _ hmem _ _ (w740289 F.y hy₁) (w740289 F.s hs₁) hap
  have hγ : (E.A : ℝ) * E.γ ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    obtain ⟨-, hZT, w441976⟩ := hE.mono (show k + 1 ≤ max (max c1 c2) (k + 2) by omega)
    have w512847 : (1 : ℝ) ≤ E.Z := by linarith [E.w472339]
    have w253622 : 0 < E.Z := by linarith
    have hβ := E.g.w751549
    have w806963 : 1 ≤ E.Z ^ (k + 1) := one_le_pow₀ w512847
    have w857782 : 1 ≤ E.sc.T := w806963.trans hZT
    have w414016 : E.Z ^ (k + 1) ≤ E.sc.T ^ (k + 1) := hZT.trans (le_self_pow₀ w857782 (by omega))
    have hγ' : E.γ ≤ (E.Z ^ (k + 1))⁻¹ := w441976.trans (inv_anti₀ (pow_pos w253622 _) w414016)
    have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos hβ w253622).le
    rw [hA]
    calc E.g.β * E.Z * E.γ ≤ E.g.β * E.Z * (E.Z ^ (k + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left hγ' (mul_pos hβ w253622).le
      _ = E.g.β * (E.Z ^ k)⁻¹ := by rw [pow_succ]; field_simp
  linarith

end

end w920300.w541013

end
