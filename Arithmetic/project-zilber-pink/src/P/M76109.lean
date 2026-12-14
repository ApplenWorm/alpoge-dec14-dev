module

public import P.M30288
import P.M67777
import P.M08489

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w260951
open w826812

variable {ι ρ κ ρ' κ' : Type} {U : Ultrafilter ι} {I : ι → Finset w656522} {E : ι → Finset ℝ}

variable (U I E) in
structure w063742 : Prop where
  names : ∀ I₀, ∀ᶠ a in (U : Filter ι), I₀ ⊆ I a
  levels : ∀ E₀ : Finset ℝ, (∀ e ∈ E₀, 0 < e) → ∀ᶠ a in (U : Filter ι), E₀ ⊆ E a
  pos : ∀ a, ∀ e ∈ E a, 0 < e

namespace w063742
variable (ex : w063742 U I E)
include ex

theorem w780036 {x : w142571 w656522} (hx : x.v887503) : ∀ᶠ a in (U : Filter ι), v349236 (I a) (E a) x := by
  obtain ⟨I₀, hI⟩ := hx.1
  obtain ⟨E₀, hE⟩ := w563432 hx.1
  filter_upwards [ex.names I₀, ex.levels E₀ hE.1] with a h₁ h₂
  exact ⟨hx, w359708.w423538 hI h₁, hE.mono h₂ (ex.pos a)⟩

theorem valid [DecidableEq ρ] [Finite κ] {s : w911996 w656522 ρ κ} (hs : s.v225906 w142571.v887503) :
    ∀ᶠ a in (U : Filter ι), s.v225906 (v349236 (I a) (E a)) := by
  filter_upwards [eventually_all.2 fun i => ex.w780036 (hs.1 i)] with a ha using ⟨ha, hs.2⟩

theorem rename {g : Equiv.Perm (v257026 w656522)} (hg : w663204 g) :
    ∀ᶠ a in (U : Filter ι), Renaming g (I a) := by
  obtain ⟨I₀, hI⟩ := hg
  filter_upwards [ex.names I₀] with a ha using w359708.w880906 hI ha

end w063742

def w456370 (I : Finset w656522) (E : Finset ℝ) (f J : w473935 w656522) (ℓ : ℕ) : Prop :=
  w079664 I E f J ℓ ∧ w597304 I E f ∧ w700316 I E f

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {J : w473935 w656522} {ℓ : ℕ}

namespace w456370
variable {I : Finset w656522} {E : Finset ℝ} {f : w473935 w656522} (h : w456370 I E f J ℓ) {s : w911996 w656522 ρ κ}
  (hs : s.v225906 (v349236 I E))
include h hs

theorem v812981 {c : ρ → κ} (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) :
    ∑ j, s.β (c j) ≤ f s := by
  have hd : ∀ j, v349236 I E (s.x (c j)) := fun j => hs.1 (c j)
  rw [← h.2.2 (fun j => s.x (c j)) (fun j => s.β (c j)) hd]
  refine w788159.le h.1.mono (w120854 hd _) hs (e := Equiv.refl ρ) ⟨fun j i => ?_, fun _ => rfl,
    fun _ => rfl⟩
  simp [w911996.v930599, Matrix.one_apply, hc]

theorem v193183 {t : w911996 w656522 ρ' κ'} (ht : t.v225906 (v349236 I E)) {c : ℝ}
    (e : f (t.v078602 s) = f (s.v078602 s) + c) : f t = f s + c := by
  have h₁ := h.2.1 t s ht hs
  have h₂ := h.2.1 s s hs hs
  linarith

end w456370

def w043177 (U : Ultrafilter ι) (f : ι → w473935 w656522) : w473935 w656522 := fun s => w973788 U fun a => f a s

variable {f : ι → w473935 w656522} (h : ∀ᶠ a in (U : Filter ι), w456370 (I a) (E a) (f a) J ℓ)
include h

theorem w542504 {s : w911996 w656522 ρ κ}
    (hs : ∀ᶠ a in (U : Filter ι), s.v225906 (v349236 (I a) (E a))) :
    Tendsto (fun a => f a s) U (𝓝 (w043177 U f s)) := by
  obtain ⟨a₀, h₀⟩ := hs.exists
  choose c hc using h₀.2
  refine w329950 U (C := max |∑ j, s.β (c j)| |J s|) ?_
  filter_upwards [h, hs] with a ha hsa
  exact abs_le_max_abs_abs (ha.v812981 hsa hc) (ha.1.le s hsa)

omit [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] in
theorem w407932 {s : w911996 w656522 ρ κ} {t : w911996 w656522 ρ' κ'}
    (hs : ∀ᶠ a in (U : Filter ι), s.v225906 (v349236 (I a) (E a)))
    {c : ℝ} (e : ∀ᶠ a in (U : Filter ι), f a t = f a s + c) : w043177 U f t = w043177 U f s + c :=
  w364654 (((w542504 h hs).add_const c).congr' (e.mono fun _ => Eq.symm))

theorem w043335 {s : w911996 w656522 ρ κ} {t : w911996 w656522 ρ' κ'}
    (hs : ∀ᶠ a in (U : Filter ι), s.v225906 (v349236 (I a) (E a)))
    (ht : ∀ᶠ a in (U : Filter ι), t.v225906 (v349236 (I a) (E a)))
    (e : ∀ᶠ a in (U : Filter ι), f a s ≤ f a t) : w043177 U f s ≤ w043177 U f t :=
  le_of_tendsto_of_tendsto (w542504 h hs) (w542504 h ht) e

variable (ex : w063742 U I E)
include ex

theorem w686258 : v602443 w142571.v887503 (w043177 U f) where
  add s s' hs hs' := by
    have v := ex.valid hs
    have v' := ex.valid hs'
    refine w364654 (((w542504 h v).add (w542504 h v')).congr' ?_)
    filter_upwards [h, v, v'] with a ha h₁ h₂ using (ha.2.1 s s' h₁ h₂).symm
  diag x β hx := by
    refine w364654 (tendsto_const_nhds.congr' ?_)
    filter_upwards [h, eventually_all.2 fun j => ex.w780036 (hx j)] with a ha hl
    exact (ha.2.2 x β hl).symm
  mono s s' p p' q hs hs' hp hp' w573381 hq := by
    refine w043335 h (ex.valid hs') (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs'] with a ha h₁ h₂
    exact ha.1.mono s s' p p' q h₁ h₂ hp hp' w573381 hq
  w881442 s u s' hs hs' hb := by
    refine w043335 h (ex.valid (w772941 hs hs')) (ex.valid hb) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs', ex.valid hb] with a ha h₁ h₂ h₃
    exact ha.1.w881442 s u s' h₁ h₂ h₃
  move s g hs hg := by
    refine (w407932 h (ex.valid hs) (c := 0) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.rename hg] with a ha h₁ hr
    refine ha.v193183 h₁ (t := s.w809305 (w142571.move g)) ⟨fun i => w459963 (h₁.1 i) hr, h₁.2⟩ ?_
    rw [add_zero]
    exact ha.1.move s s g h₁ h₁ hr
  context s I₁ I₂ x' hs hI hx' w738173 hd := by
    refine (w407932 h (ex.valid hs) (c := 0) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.w780036 hx', ex.names I₁, ex.names I₂] with a ha h₁ hl e₁ e₂
    refine ha.v193183 h₁ (t := s.w809305 fun x => x.add x')
      ⟨fun i => w535423 (h₁.1 i) hl, h₁.2⟩ ?_
    rw [add_zero]
    exact ha.1.context s s I₁ I₂ x' h₁ h₁ hI hl w738173 hd e₁ e₂
  raise s c hs := by
    refine w407932 h (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs] with a ha h₁
    exact ha.v193183 h₁ (t := s.w232864 fun i => s.β i + c) h₁ (ha.1.raise s s c h₁ h₁)

omit h in
theorem w156307 {P : ι → Finset ℕ}
    (w473136 : ∀ ℓ : ℕ, ℓ.Prime → ∀ᶠ a in (U : Filter ι), ℓ ∈ P a)
    {Δ : ι → ℕ → w473935 w656522} (w767405 : ∀ a, ∀ ℓ ∈ P a, w456370 (I a) (E a) (Δ a ℓ) J ℓ)
    (star : ∀ a, w679511 (I a) (E a) J (P a) (Δ a)) :
    w988133 w142571.v887503 J fun ℓ => w043177 U fun a => Δ a ℓ := by
  have hst (ℓ : ℕ) (hℓ : ℓ.Prime) : ∀ᶠ a in (U : Filter ι), w456370 (I a) (E a) (Δ a ℓ) J ℓ :=
    (w473136 ℓ hℓ).mono fun a ha => w767405 a ℓ ha
  refine ⟨fun ℓ hℓ => w686258 (hst ℓ hℓ) ex, fun ℓ hℓ => ?_, fun ℓ hℓ => ?_, ?_⟩
  · intro _ _ _ _ _ _ s i hs hs'
    refine (w407932 (hst ℓ hℓ) (ex.valid hs) (c := 0) ?_).trans (add_zero _)
    filter_upwards [hst ℓ hℓ, ex.valid hs, ex.valid hs'] with a ha h₁ h₂
    rw [add_zero]
    exact ha.1.prime s i h₁ h₂
  · intro _ _ _ _ _ s hs
    refine le_of_tendsto (w542504 (hst ℓ hℓ) (ex.valid hs)) ?_
    filter_upwards [hst ℓ hℓ, ex.valid hs] with a ha h₁ using ha.1.le s h₁
  · intro _ _ _ _ _ s hs P₀ hP₀ ε hε
    beta_reduce
    have T := tendsto_finsetSum P₀ fun ℓ hℓ =>
      ((w542504 (hst ℓ (hP₀ ℓ hℓ)) (ex.valid hs)).const_sub (J s)).const_mul (Real.log ℓ)
    obtain ⟨a, hlt, hsub, h₁⟩ := ((T.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).and
      (((eventually_all_finset P₀).2 fun ℓ hℓ => w473136 ℓ (hP₀ ℓ hℓ)).and (ex.valid hs))).exists
    obtain ⟨sh, w, w800729, hw, hle⟩ := star a s h₁ (ε / 2) (half_pos hε)
    refine ⟨sh, w, w800729, hw, ?_⟩
    have := sum_le_sum_of_subset_of_nonneg hsub fun ℓ hℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg ℓ) (sub_nonneg.2 ((w767405 a ℓ hℓ).1.le s h₁))
    linarith

end w357961.v174784.w260951
