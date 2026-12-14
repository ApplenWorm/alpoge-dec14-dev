module

public import P.M31797
public import P.M30288

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w114273
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ}
  {I : Finset w656522} {j : ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem w350235 (s : w911996 w656522 ρ κ) (I : Finset w656522) (E : Finset ℝ) (j : ℕ) :
    Function.Injective fun u : ρ × κ × w731238 I j => w315550 s I E j u.1 u.2.1 u.2.2 := by
  rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  have h1 := congrFun h (.inl false)
  have h2 := congrFun h (.inl true)
  simp [w315550] at h1 h2
  rw [h1.1, h2.1, w731238.w899790 h1.2]

def w297075 (s : w911996 w656522 ρ κ) (I : Finset w656522) (E : Finset ℝ) (j : ℕ) : v394223 (w992292 E) where
  U := ρ × κ × w731238 I j
  X := w152394 ρ κ I j
  c u := s.v u.1 u.2.1
  l u := w315550 s I E j u.1 u.2.1 u.2.2
  inj := w350235 s I E j

theorem w972494 (φ : w315049 (w992292 E)) (s : w911996 w656522 ρ κ) :
    (w297075 s I E j).val φ (.inl false) (w219733 s I E j (.inl false)) =
      φ.w167355 (w158275 s I E j) (w219733 s I E j) := by
  unfold v394223.val
  congr 1
  · funext z
    simp only [v394223.w401430, w297075, w158275]
    refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun r _ =>
      (Fintype.sum_prod_type _).trans (sum_congr rfl fun i _ => sum_congr rfl fun ω _ =>
        by dsimp only; congr 1))
  · funext v a
    rcases v with (_ | _) | e <;> simp [w219733]

def w419720 (φ : w315049 (w992292 E)) (v : Matrix ρ κ ℤ) (s' : w911996 w656522 ρ' κ') (I : Finset w656522) (j : ℕ)
    (h : (∃ r i, v r i ≠ 0) ∨ ∃ u, (w297075 s' I E j).c u ≠ 0) : v479324 ρ κ E :=
  ⟨φ, v, w297075 s' I E j, w219733 s' I E j (.inl false), h⟩

theorem w822257 (φ : w315049 (w992292 E)) (s : w911996 w656522 ρ κ) (s' : w911996 w656522 ρ' κ') (hj : #I ≤ j)
    (h : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (w297075 s' I E j).c u ≠ 0) :
    φ.w167355 (w158275 (s.v078602 s') I E j) (w219733 (s.v078602 s') I E j) =
      (w419720 φ s.v s' I j h).v494687 (w637552 s.x I E j) fun i => s.β i - w514920 (s.x i) I j := by
  obtain ⟨w644953⟩ := w731238.v221347 hj
  rw [← w972494, v479324.v494687]
  refine (v394223.w295535 φ (.inl false) (N := w297075 (s.v078602 s') I E j)
    (N' := (w419720 φ s.v s' I j h).w917848 (w637552 s.x I E j))
    (fun | .inl u => (.inl u.1, .inl u.2.1, u.2.2) | .inr u => (.inr u.1, .inr u.2.1, u.2.2))
    ?_ ?_ ?_ ?_ ?_).symm
  · rintro ⟨r | r, i | i, ω⟩ hu
    · exact absurd ⟨.inl (r, i, ω), rfl⟩ hu
    iterate 2 simp [w297075, w911996.v078602, w911996.v108763]
    · exact absurd ⟨.inr (r, i, ω), rfl⟩ hu
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) <;> simp [w297075, v479324.w917848, w419720, w911996.v078602, w911996.v108763]
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) (⟨r', i', ω'⟩ | ⟨r', i', ω'⟩) v
    · simp only [v479324.w917848]
      rw [v479324.w270074]
      rcases v with (_ | _) | a
      iterate 2
        change _ ↔ _ ∧ ω = ω'
        simp [w297075, w315550, v498322, w731238.w899790.eq_iff]
      · simp only [w297075, w315550, v498322, v763995, w637552, w911996.v078602, w911996.v108763, Sum.elim_inl,
          Prod.mk.injEq, Sum.inl.injEq]
        refine and_congr_right fun h => ?_
        subst h
        exact Setoid.ker_def.symm
    all_goals rcases v with (_ | _) | a <;>
      simp [w297075, v479324.w917848, v479324.w223371, w419720, w315550, w911996.v078602, w911996.v108763]
  · exact h.elim (fun ⟨r, i, hr⟩ => ⟨.inl (r, i, w644953), by simpa [v479324.w917848, w419720] using hr⟩)
      fun ⟨u, hu⟩ => ⟨.inr u, hu⟩
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) <;>
      simp [v479324.w917848, v479324.wt, v479324.w223371, v498322, w297075, w315550, w219733, w419720, w911996.v078602,
        w911996.v108763]

theorem w165876 (K K' : ℝ) :
    Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ) * (2 / 2 ^ p.2) + K * (v489123 p.2 * (p.2 + 1)) + K' / p.1)
      w652370 (𝓝 0) := by
  have h2 : Tendsto (fun j : ℕ => (2 : ℝ) / 2 ^ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hw : Tendsto (fun j : ℕ => v489123 j * (j + 1)) atTop (𝓝 0) := by
    have h := (((tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_add_atTop_nat 1)).const_mul 4).sqrt
    rw [mul_zero, Real.sqrt_zero] at h
    refine h.congr fun j => ?_
    rw [Function.comp_apply, v489123, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ j + 1),
      ← Real.sqrt_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    ring
  have hL := ((tendsto_const_div_atTop_nhds_zero_nat K').comp tendsto_fst).mono_left
    (curry_le_prod (m := (hyperfilter ℕ : Filter ℕ)))
  have hj := Tendsto.curry (la := atTop) (lb := (hyperfilter ℕ : Filter ℕ)) (lc := 𝓝 0)
    (f := fun L j : ℕ => (L : ℝ) * (2 / 2 ^ j) + K * (v489123 j * (j + 1))) (.of_forall fun L => by
      simpa using ((h2.const_mul (L : ℝ)).add (hw.const_mul K)).mono_left Nat.hyperfilter_le_atTop)
  rw [← add_zero (0 : ℝ)]
  exact hj.add hL

theorem w166800 (j₀ : ℕ) : ∀ᶠ p in w652370, 0 < p.1 ∧ j₀ ≤ p.2 := by
  unfold w652370
  exact eventually_curry_iff.2 ((eventually_gt_atTop 0).mono fun L hL =>
    ((eventually_ge_atTop j₀).filter_mono Nat.hyperfilter_le_atTop).mono fun j hj => ⟨hL, hj⟩)

end w357961.v174784.w114273
