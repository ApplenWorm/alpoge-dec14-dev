module

public import P.M31797
public import P.M30288

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w114273
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ} {I : Finset w656522} {j : ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem w350235 (s : w911996 w656522 ρ κ) (I : Finset w656522) (E : Finset ℝ) (j : ℕ) :
    Function.Injective fun u : ρ × κ × w731238 I j => w315550 s I E j u.1 u.2.1 u.2.2 := by
  rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrFun h (.inl false))
  obtain ⟨h3, -⟩ := Prod.ext_iff.1 (congrFun h (.inl true))
  rw [show i = i' from Sum.inl.inj h1, show ω = ω' from w731238.w899790 h2, show r = r' from Sum.inr.inj h3]

def w297075 (s : w911996 w656522 ρ κ) (I : Finset w656522) (E : Finset ℝ) (j : ℕ) : v394223 (w992292 E) where
  U := ρ × κ × w731238 I j
  X := w152394 ρ κ I j
  c u := s.v u.1 u.2.1
  l u := w315550 s I E j u.1 u.2.1 u.2.2
  inj := w350235 s I E j

theorem w972494 (φ : w315049 (w992292 E)) (s : w911996 w656522 ρ κ) :
    (w297075 s I E j).val φ (.inl false) (w219733 s I E j (.inl false)) = φ.w167355 (w158275 s I E j) (w219733 s I E j) := by
  have h1 : (w297075 s I E j).w401430 = w158275 s I E j := funext fun z => by
    refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun r _ => (Fintype.sum_prod_type _).trans ?_)
    exact sum_congr rfl fun i _ => sum_congr rfl fun ω _ => w229764 Iff.rfl
  refine congrArg₂ φ.w167355 h1 (funext₂ fun p a => ?_)
  rcases p with (_ | _) | _ <;> simp [w219733]

def w419720 (φ : w315049 (w992292 E)) (v : Matrix ρ κ ℤ) (s' : w911996 w656522 ρ' κ') (I : Finset w656522) (j : ℕ)
    (h : (∃ r i, v r i ≠ 0) ∨ ∃ u, (w297075 s' I E j).c u ≠ 0) : v479324 ρ κ E :=
  ⟨φ, v, w297075 s' I E j, w219733 s' I E j (.inl false), h⟩

theorem w822257 (φ : w315049 (w992292 E)) (s : w911996 w656522 ρ κ) (s' : w911996 w656522 ρ' κ') (hj : #I ≤ j)
    (h : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (w297075 s' I E j).c u ≠ 0) :
    φ.w167355 (w158275 (s.v078602 s') I E j) (w219733 (s.v078602 s') I E j) =
      (w419720 φ s.v s' I j h).v494687 (w637552 s.x I E j) fun i => s.β i - w514920 (s.x i) I j := by
  have := w731238.v221347 hj
  rw [← w972494]
  refine (v394223.w295535 (N := w297075 (s.v078602 s') I E j) (N' := (w419720 φ s.v s' I j h).w917848 (w637552 s.x I E j))
    φ _ (Sum.elim (fun u => (.inl u.1, .inl u.2.1, u.2.2)) fun u => (.inr u.1, .inr u.2.1, u.2.2))
    ?_ ?_ ?_ (v479324.w757812 ..) ?_).symm
  · rintro ⟨r | r, i | i, ω⟩ hu
    · exact absurd ⟨.inl (r, i, ω), rfl⟩ hu
    · exact Int.cast_zero
    · exact Int.cast_zero
    · exact absurd ⟨.inr (r, i, ω), rfl⟩ hu
  · rintro (_ | _) <;> rfl
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) (⟨r', i', ω'⟩ | ⟨r', i', ω'⟩) p
    · refine Prod.ext_iff.trans (Iff.trans ?_ (v479324.w270074 ..).symm)
      rcases p with (_ | _) | a
      · exact and_congr (by simp [w297075, w315550, v498322]) w731238.w899790.eq_iff
      · exact and_congr (by simp [w297075, w315550, v498322]) w731238.w899790.eq_iff
      · refine (and_congr_right fun hi => ?_).trans (and_congr_left' (by simp [w297075, w315550, v498322]))
        obtain rfl : i = i' := Sum.inl.inj (Sum.inl.inj hi)
        rfl
    · refine ⟨fun hp => ?_, fun hp => by cases hp⟩
      rcases p with (_ | _) | a <;> cases congrArg Prod.fst hp
    · refine ⟨fun hp => ?_, fun hp => by cases hp⟩
      rcases p with (_ | _) | a <;> cases congrArg Prod.fst hp
    · refine Iff.trans ?_ Sum.inr_injective.eq_iff.symm
      rcases p with (_ | _) | a <;> simp [w419720, w297075, w315550, w911996.v078602, w911996.v108763]
  · rintro (_ | _) <;> rfl

theorem w165876 (K K' : ℝ) :
    Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ) * (2 / 2 ^ p.2) + K * (v489123 p.2 * (p.2 + 1)) + K' / p.1) w652370 (𝓝 0) := by
  have h1 : Tendsto (fun j : ℕ => (2 / 2 ^ j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h2 : Tendsto (fun j : ℕ => v489123 j * (j + 1)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ 2 / 2 ^ (j + 1) * 4) atTop (𝓝 (0 * 4)) :=
      ((tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).comp (tendsto_add_atTop_nat 1)).mul_const 4
    have h4 := h3.sqrt
    rw [zero_mul, Real.sqrt_zero] at h4
    refine h4.congr fun j => ?_
    rw [v489123, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ j + 1), ← Real.sqrt_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    ring
  refine Metric.tendsto_nhds.2 fun ε hε => eventually_curry_iff.2 ?_
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_const_div_atTop_nhds_zero_nat K') (ε / 2) (half_pos hε)] with L hL
  have h5 := (h1.const_mul (L : ℝ)).add (h2.const_mul K)
  rw [mul_zero, mul_zero, add_zero] at h5
  refine ((Metric.tendsto_nhds.1 h5 (ε / 2) (half_pos hε)).mono fun j hj => ?_).filter_mono
    (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  rw [dist_zero_right] at hL hj ⊢
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem w166800 (j₀ : ℕ) : ∀ᶠ p in w652370, 0 < p.1 ∧ j₀ ≤ p.2 := by
  refine eventually_curry_iff.2 ((eventually_gt_atTop 0).mono fun L hL => ?_)
  exact ((eventually_ge_atTop j₀).mono fun j hj => ⟨hL, hj⟩).filter_mono
    (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)

end w357961.v174784.w114273
