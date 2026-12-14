module
public import P.M46995
public import P.M00577
public import P.M79874
public import P.M01645
public import P.M90789
public import P.M29024

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w082010
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w920300.w047857

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r : ℕ}

omit [Fact p.Prime] in
private theorem w871100 {f γ : ℝ → ℝ≥0} (hf : Measurable f) (hγ : w485894 p γ) (hle : ∀ μ, f μ ≤ γ μ) :
    w485894 p f := by
  refine ⟨hf, ?_⟩
  obtain ⟨B, hB⟩ := hγ.2
  refine ⟨B, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (hle μ).trans (hB ⟨μ, hμ, rfl⟩)

omit [Fact p.Prime] in
private theorem w286979 {f γ : ℝ → ℝ≥0} (hf : w485894 p f) (hγ : w485894 p γ) : w485894 p (f + γ) := by
  refine ⟨hf.1.add hγ.1, ?_⟩
  obtain ⟨B, hB⟩ := hf.2
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨B + C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact add_le_add (hB ⟨μ, hμ, rfl⟩) (hC ⟨μ, hμ, rfl⟩)

omit [Fact p.Prime] in
private theorem w288906 (k : ℕ) {f : ℝ → ℝ≥0} (hf : w485894 p f) : w485894 p (k • f) := by
  have hm : Measurable (k • f) := by
    have : k • f = fun μ => (k : ℝ≥0) * f μ := by
      funext μ
      simp [nsmul_eq_mul]
    rw [this]
    exact measurable_const.mul hf.1
  refine ⟨hm, ?_⟩
  obtain ⟨B, hB⟩ := hf.2
  refine ⟨k • B, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact nsmul_le_nsmul_right (hB ⟨μ, hμ, rfl⟩) k

private theorem w773411 {ω c : ℝ → ℝ≥0} (hω : w485894 p ω) (hc : w485894 p c) (i : Fin (r + 1)) (m : ℕ) :
    w727035 p (w883580.Cone.w750049 (w029659 r (w883580.Cone.w398937 1 ω) (w883580.Cone.w398937 1 c) i) p m) := by
  have hγ : w485894 p ((r - (i : ℕ)) • ω + c) := w286979 (w288906 _ hω) hc
  have w908846 : ∀ k μ, w029659 r (w883580.Cone.w398937 1 ω) (w883580.Cone.w398937 1 c) i k μ ≤
      ((r - (i : ℕ)) • ω + c) μ := by
    intro k μ
    simp only [w029659, w883580.Cone.w398937, Pi.add_apply, Pi.smul_apply]
    split_ifs <;> simp
  have hmeas : ∀ k, Measurable (w029659 r (w883580.Cone.w398937 1 ω) (w883580.Cone.w398937 1 c) i k) := by
    intro k
    have h1 := (w288906 (r - (i : ℕ)) hω).1
    simp only [w029659, w883580.Cone.w398937]
    split_ifs
    · exact h1.add hc.1
    · simp only [_root_.smul_zero, add_zero]
      exact measurable_const
  refine ⟨w871100 ?_ hγ fun μ => ?_, fun μ hμ => ?_⟩
  · exact ((hmeas m).sub (hmeas (m + 1))).indicator w883580.Cone.w196528
  · simp only [w883580.Cone.w750049, w883580.v036057]
    exact (Set.indicator_le_self _ _ μ).trans (tsub_le_self.trans (w908846 m μ))
  · simp only [w883580.Cone.w750049, w883580.v036057]
    exact Set.indicator_of_notMem hμ _

private theorem w582817 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ∀ m, w727035 p (w883580.Cone.w750049 a p m)) (g : w328301)
    {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) : g • w883580.w255659 S n a E = w883580.w255659 S n a (w205776 g E) := by
  rw [w883580.Cone.w364825, w883580.Cone.w364825, w093033]
  exact w660159 fun m hm => (S.w907751 (ha m) (Finset.mem_range.1 hm)).eqv g E hE

private theorem w421955 {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α m, w727035 p (w883580.Cone.w750049 (A α) p m)) (g : w328301) {F : w131897 → σ → ZMod (p ^ n)} (hF : w369767 F) :
    g • w883580.Cone.v896483 S n A F = w883580.Cone.v896483 S n A (w205776 g F) := by
  simp only [w883580.Cone.v896483, w093033]
  exact w660159 fun α _ => w582817 S (hA α) g (((w834876 (E := fun α ω => F ω α)).1 hF).1 α)

theorem w609239 {Z : w131897 → Fin (r + 1) → ZMod (p ^ 1)} (w512847 : w369767 Z) {Δ : Type} {Z' : w131897 → Δ}
    (w517611 : Indep Z Z') :
    ∃ (ι : ℕ ↪ ℕ) (g : w328301), w205776 g Z = w931268 ι r ∧
      (w036615.v114596 (w490805 (p ^ (0 + 1)) ι (r + 1))).w490609 (w205776 g Z') := by
  classical
  obtain ⟨B, hB, hoff⟩ := w369767.w503276 w512847 w517611
  have hq : 2 ≤ p ^ 1 := by rw [pow_one]; exact (Fact.out : p.Prime).two_le
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨g, hg, hcov⟩ := w036615.w117881 (q := p ^ 1) (E := fun (α : Fin (r + 1)) ω => Z ω α) hq hB w512847
    (Fin.valEmbedding.trans (Function.Embedding.refl ℕ))
  refine ⟨Function.Embedding.refl ℕ, g⁻¹, ?_, ?_⟩
  · funext ω l
    have h1 := congrFun (hg l) (g.1 ω)
    simp only [w205776, Function.comp_apply, Equiv.symm_apply_apply] at h1
    show Z ((g⁻¹ : w328301).1.symm ω) l = w357546 (Function.Embedding.refl ℕ) (v663444 (l : ℕ) : w617383 p 0) ω
    have h2 : (g⁻¹ : w328301).1.symm ω = g.1 ω := by
      rw [Subgroup.coe_inv, Equiv.Perm.inv_def, Equiv.symm_symm]
    rw [h2, ← h1, w357546, w037283]
    rfl
  · have h2 : (w036615.mk g (Finset.univ.image fun α : Fin (r + 1) =>
        v558972 (p ^ 1) ((Fin.valEmbedding.trans (Function.Embedding.refl ℕ)) α))).w490609 Z' :=
      ⟨hoff.1, hcov ▸ hoff.2⟩
    have h3 := w063112.w968837 h2 g⁻¹
    convert h3 using 1
    simp only [w036615.move, w036615.v114596, inv_mul_cancel]
    congr 1
    ext x
    simp [w490805, Fin.exists_iff]


theorem w662201 {Z : w131897 → Fin (r + 1) → ZMod (p ^ 1)} (w512847 : w369767 Z) {ω c : ℝ → ℝ≥0}
    (hω : w485894 p ω) (hc : w485894 p c) (g : w328301) (w : v617641) :
    g • w497057 S 1 (w029659 r (w883580.Cone.w398937 1 ω) (w883580.Cone.w398937 1 c)) Z w =
      w497057 S 1 (w029659 r (w883580.Cone.w398937 1 ω) (w883580.Cone.w398937 1 c)) (w205776 g Z) w := by
  have hA : ∀ (i : Fin (r + 1)) m,
      w727035 p (w883580.Cone.w750049 (w029659 r (w883580.Cone.w398937 1 ω) (w883580.Cone.w398937 1 c) i) p m) :=
    w773411 hω hc
  cases w with
  | none =>
    exact w421955 S (fun α m => hA (Fin.rev α) m) g w512847
  | some v =>
    exact w421955 S hA g (w137077.w954222 w512847 _)


end w920300.w047857.w082010
