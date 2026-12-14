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
    ∀ᶠ a in (U : Filter ι), s.v225906 (v349236 (I a) (E a)) :=
  (eventually_all.2 fun i => ex.w780036 (hs.1 i)).mono fun _ h => ⟨h, hs.2⟩

theorem rename {g : Equiv.Perm (v257026 w656522)} (hg : w663204 g) : ∀ᶠ a in (U : Filter ι), Renaming g (I a) :=
  hg.elim fun I₀ h => (ex.names I₀).mono fun _ => w359708.w880906 h

end w063742

def w456370 (I : Finset w656522) (E : Finset ℝ) (f J : w473935 w656522) (ℓ : ℕ) : Prop :=
  w079664 I E f J ℓ ∧ w597304 I E f ∧ w700316 I E f

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {J : w473935 w656522} {ℓ : ℕ}

namespace w456370
variable {I : Finset w656522} {E : Finset ℝ} {f : w473935 w656522} (h : w456370 I E f J ℓ) {s : w911996 w656522 ρ κ}
  (hs : s.v225906 (v349236 I E))
include h hs

theorem v812981 {c : ρ → κ} (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) : ∑ j, s.β (c j) ≤ f s := by
  have w578634 : w788159 (w911996.v930599 (fun j => s.x (c j)) fun j => s.β (c j)) s (Equiv.refl ρ) c :=
    ⟨fun j i => (Matrix.one_apply (α := ℤ)).trans (hc i j).symm, fun _ => rfl, fun _ => rfl⟩
  exact (h.2.2 _ _ fun j => hs.1 (c j)).ge.trans (w578634.le h.1.mono (w120854 (fun _ => hs.1 _) _) hs)

theorem v193183 {t : w911996 w656522 ρ' κ'} (ht : t.v225906 (v349236 I E)) {c : ℝ} (e : f (t.v078602 s) = f (s.v078602 s) + c) :
    f t = f s + c := by
  have e₁ : f (t.v078602 s) = f t + f s := h.2.1 t s ht hs
  have e₂ : f (s.v078602 s) = f s + f s := h.2.1 s s hs hs
  linarith

end w456370

def w043177 (U : Ultrafilter ι) (f : ι → w473935 w656522) : w473935 w656522 := fun s => w973788 U fun a => f a s

variable {f : ι → w473935 w656522} (h : ∀ᶠ a in (U : Filter ι), w456370 (I a) (E a) (f a) J ℓ)
include h

theorem w542504 {s : w911996 w656522 ρ κ} (hs : ∀ᶠ a in (U : Filter ι), s.v225906 (v349236 (I a) (E a))) :
    Tendsto (fun a => f a s) U (𝓝 (w043177 U f s)) := by
  obtain ⟨_, h₀⟩ := hs.exists
  choose c hc using h₀.2
  refine w329950 U (C := max |∑ j, s.β (c j)| |J s|) ?_
  filter_upwards [h, hs] with a ha w573381
  exact abs_le_max_abs_abs (ha.v812981 w573381 hc) (ha.1.le s w573381)

omit [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] in
theorem w407932 {s : w911996 w656522 ρ κ} {t : w911996 w656522 ρ' κ'} (hs : ∀ᶠ a in (U : Filter ι), s.v225906 (v349236 (I a) (E a)))
    {c : ℝ} (e : ∀ᶠ a in (U : Filter ι), f a t = f a s + c) : w043177 U f t = w043177 U f s + c :=
  w364654 (((w542504 h hs).add_const c).congr' (e.mono fun _ => Eq.symm))

theorem w043335 {s : w911996 w656522 ρ κ} {t : w911996 w656522 ρ' κ'} (hs : ∀ᶠ a in (U : Filter ι), s.v225906 (v349236 (I a) (E a)))
    (ht : ∀ᶠ a in (U : Filter ι), t.v225906 (v349236 (I a) (E a))) (e : ∀ᶠ a in (U : Filter ι), f a s ≤ f a t) :
    w043177 U f s ≤ w043177 U f t :=
  le_of_tendsto_of_tendsto (w542504 h hs) (w542504 h ht) e

variable (ex : w063742 U I E)
include ex

theorem w686258 : v602443 w142571.v887503 (w043177 U f) where
  add s s' hs hs' := by
    refine w364654 (((w542504 h (ex.valid hs)).add (w542504 h (ex.valid hs'))).congr' ?_)
    filter_upwards [h, ex.valid hs, ex.valid hs'] with a ha w573381 hv'
    exact (ha.2.1 s s' w573381 hv').symm
  diag x β hx := by
    refine w364654 (tendsto_const_nhds.congr' ?_)
    filter_upwards [h, ex.valid (w120854 hx β)] with a ha w573381
    exact (ha.2.2 x β w573381.1).symm
  mono s s' p p' q hs hs' e e' w573381 hq := by
    refine w043335 h (ex.valid hs') (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs'] with a ha h₁ h₂
    exact ha.1.mono s s' p p' q h₁ h₂ e e' w573381 hq
  w881442 s u s' hs hs' hu := by
    refine w043335 h (ex.valid (w772941 hs hs')) (ex.valid hu) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs', ex.valid hu] with a ha h₁ h₂ h₃
    exact ha.1.w881442 s u s' h₁ h₂ h₃
  move s g hs hg := by
    refine (w407932 h (ex.valid hs) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.rename hg] with a ha w573381 w876644
    exact ha.v193183 (t := s.w809305 (w142571.move g)) w573381 ⟨fun i => w459963 (w573381.1 i) w876644, w573381.2⟩
      ((ha.1.move s s g w573381 w573381 w876644).trans (add_zero _).symm)
  context s I₁ I₂ x' hs on hx' w937026 hd := by
    refine (w407932 h (ex.valid hs) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.w780036 hx', ex.names I₁, ex.names I₂] with a ha w573381 loc h₁ h₂
    exact ha.v193183 (t := s.w809305 fun x => x.add x') w573381 ⟨fun i => w535423 (w573381.1 i) loc, w573381.2⟩
      ((ha.1.context s s I₁ I₂ x' w573381 w573381 on loc w937026 hd h₁ h₂).trans (add_zero _).symm)
  raise s c hs := by
    refine w407932 h (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs] with a ha w573381
    exact ha.v193183 (t := s.w232864 fun i => s.β i + c) w573381 w573381 (ha.1.raise s s c w573381 w573381)

theorem w494821 [DecidableEq κ] {s : w911996 w656522 ρ κ} {i : κ} (hs : s.v225906 w142571.v887503)
    (hi : (s.w680292 i ℓ 1).v225906 w142571.v887503) : w043177 U f (s.w680292 i ℓ 1) = w043177 U f s := by
  refine (w407932 h (ex.valid hs) ?_).trans (add_zero _)
  filter_upwards [h, ex.valid hs, ex.valid hi] with a ha h₁ h₂
  exact (ha.1.prime s i h₁ h₂).trans (add_zero _).symm

theorem w709579 {s : w911996 w656522 ρ κ} (hs : s.v225906 w142571.v887503) : w043177 U f s ≤ J s := by
  refine le_of_tendsto (w542504 h (ex.valid hs)) ?_
  filter_upwards [h, ex.valid hs] with a ha w573381
  exact ha.1.le s w573381

omit h in
theorem w156307 {P : ι → Finset ℕ} (w473136 : ∀ ℓ : ℕ, ℓ.Prime → ∀ᶠ a in (U : Filter ι), ℓ ∈ P a)
    {Δ : ι → ℕ → w473935 w656522} (w767405 : ∀ a, ∀ ℓ ∈ P a, w456370 (I a) (E a) (Δ a ℓ) J ℓ)
    (star : ∀ a, w679511 (I a) (E a) J (P a) (Δ a)) :
    w988133 w142571.v887503 J fun ℓ => w043177 U fun a => Δ a ℓ :=
  have h : ∀ {ℓ : ℕ}, ℓ.Prime → ∀ᶠ a in (U : Filter ι), w456370 (I a) (E a) (Δ a ℓ) J ℓ :=
    fun hℓ => (w473136 _ hℓ).mono fun a => w767405 a _
  { w727006 := fun _ hℓ => w686258 (h hℓ) ex
    prime := fun _ hℓ _ _ _ _ _ _ _ _ hs hi => w494821 (h hℓ) ex hs hi
    le := fun _ hℓ _ _ _ _ _ _ hs => w709579 (h hℓ) ex hs
    star := fun s hs P₀ hP ε hε => by
      have lim : Tendsto (fun a => ∑ ℓ ∈ P₀, Real.log ℓ * (J s - Δ a ℓ s)) U
          (𝓝 (∑ ℓ ∈ P₀, Real.log ℓ * (J s - w043177 U (fun a => Δ a ℓ) s))) :=
        tendsto_finsetSum _ fun ℓ hℓ => ((w542504 (h (hP ℓ hℓ)) (ex.valid hs)).const_sub _).const_mul _
      have sub : ∀ᶠ a in (U : Filter ι), ∀ ℓ ∈ P₀, ℓ ∈ P a :=
        (eventually_all_finset P₀).2 fun ℓ hℓ => w473136 ℓ (hP ℓ hℓ)
      obtain ⟨a, w305471, w573381, hsub⟩ :=
        ((lim.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).and ((ex.valid hs).and sub)).exists
      obtain ⟨sh, w, share, w758493, w353121⟩ := star a s w573381 (ε / 2) (half_pos hε)
      have more : ∑ ℓ ∈ P₀, Real.log ℓ * (J s - Δ a ℓ s) ≤ ∑ ℓ ∈ P a, Real.log ℓ * (J s - Δ a ℓ s) :=
        sum_le_sum_of_subset_of_nonneg hsub fun ℓ hℓ _ =>
          mul_nonneg (Real.log_natCast_nonneg ℓ) (sub_nonneg.2 ((w767405 a ℓ hℓ).1.le s w573381))
      exact ⟨sh, w, share, w758493, by linarith⟩ }

end w357961.v174784.w260951
