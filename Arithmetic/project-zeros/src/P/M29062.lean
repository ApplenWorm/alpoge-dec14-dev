module

public import P.M74226

@[expose] public section

open Filter
noncomputable section
namespace w357961.w080701.w771964
variable {p : ℕ} [Fact p.Prime]

theorem w373969 : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (w864331 p 0) h
theorem w621666 : w814820 (e p 0 + e p 1) = w864331 p 0 + w864331 p 1 := by
  rw [w310011, w836425, w836425]
theorem w296495 : w736061 p (w864331 p 0 + w864331 p 1) :=
  w621666 (p := p) ▸ w883922 w373969
theorem w014750 : w603502 (w864331 p 0 + w864331 p 1) = e p 0 + e p 1 :=
  w621666 (p := p) ▸ w404512 w373969
theorem w148590 {c : ZMod p} (hc : c ≠ 0) {φ : w042895 p} : w736061 p (c • φ) ↔ w736061 p φ :=
  ⟨fun h => inv_smul_smul₀ hc φ ▸ h.smul (inv_ne_zero hc), fun h => h.smul hc⟩
theorem w320261 {c : ZMod p} (hc : c ≠ 0) {φ : w042895 p} (h : w736061 p φ) :
    w603502 (c • φ) = c • w603502 φ := by
  rw [← w404512 (smul_ne_zero hc (w420937 h)), w806892, w520297 h]
theorem w665568 (ι : ℕ ↪ ℕ) (c : ZMod p) (φ : w042895 p) : w946462 ι (c • φ) = c • w946462 ι φ := rfl

theorem w189006 {v : v954643 p} (w573381 : v ≠ 0) : ∃ i, w864331 p i v ≠ 0 :=
  not_forall.1 fun h => w573381 (Finsupp.ext h)

theorem w945369 {φ : w042895 p} (hφ : w736061 p φ) : ∃ v, φ v ≠ 0 :=
  not_forall.1 fun h => hφ.1 (LinearMap.ext h)

theorem w763920 {v : v954643 p} {φ : w042895 p} (hφ : w736061 p φ) (h : φ v ≠ 0) :
    ∃ g : w921064 p, g.1 (e p 0) = v ∧ w246182 g (w864331 p 0) = (φ v)⁻¹ • φ := by
  obtain ⟨g, hg⟩ := w921064.w911203 (n := 1) (fun _ => v) (fun _ => (φ v)⁻¹ • φ)
    (fun _ => hφ.smul (inv_ne_zero h)) (fun i j => by simp [Subsingleton.elim i j, h])
  exact ⟨g, hg 0⟩

theorem w126647 (ι : ℕ ↪ ℕ) : ∃ g : w921064 p,
    (∀ v ∈ [e p 0, e p 1, e p 0 + e p 1], g.1 v = w166090 ι v) ∧
    ∀ φ ∈ [w864331 p 0, w864331 p 1, w864331 p 0 + w864331 p 1], w246182 g φ = w946462 ι φ := by
  obtain ⟨g, hg⟩ := w921064.w911203 (n := 2) (fun i => e p (ι i)) (fun i => w864331 p (ι i))
    (fun _ => w689043 _) (fun i j => by simp [Fin.val_inj])
  have h0 := hg 0
  have h1 := hg 1
  simp at h0 h1
  have a := h0.2.trans (w404810 ι 0).symm
  have b := h1.2.trans (w404810 ι 1).symm
  refine ⟨g, by simp [h0, h1], by simp [a, b]; exact congrArg₂ (· + ·) a b⟩

def v388146 (p : ℕ) [Fact p.Prime] : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
  .mkOfDetNeZero !![0, -1; 1, 0] (by simp)
theorem w287769 : v388146 p • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) := by
  simp [OnePoint.smul_infty_eq_ite, v388146]
theorem w206016 : v388146 p • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty := by
  simp [OnePoint.smul_some_eq_ite, v388146]
theorem w568067 {s : ZMod p} (hs : s ≠ 0) :
    v388146 p • (s : OnePoint (ZMod p)) = (-s⁻¹ : ZMod p) := by
  simp [OnePoint.smul_some_eq_ite, v388146, hs, neg_div]

theorem w639001 (s : OnePoint (ZMod p)) :
    (∃ c : ZMod p, c ≠ 0 ∧ w814820 (w924615 s) = c • w953457 (v388146 p • s)) ∧
      ∃ c : ZMod p, c ≠ 0 ∧ w953457 s = w814820 (c • w924615 (v388146 p • s)) := by
  induction s using OnePoint.rec with
  | infty => exact ⟨⟨-1, by simp, by simp [w287769, w924615, w953457]⟩, 1, one_ne_zero, by
      simp [w287769, w924615, w953457]⟩
  | coe s =>
    rcases eq_or_ne s 0 with rfl | hs
    · exact ⟨⟨1, one_ne_zero, by simp [w206016, w924615, w953457]⟩, -1, by simp,
        by simpa [w206016, w924615, w953457] using (w806892 (-1) (e p 1)).symm⟩
    · refine ⟨⟨-s, neg_ne_zero.2 hs, ?_⟩, s, hs, ?_⟩ <;>
        simp only [w568067 hs, w924615, w953457, w310011, w806892, w836425, smul_add,
          smul_sub, smul_smul] <;> field_simp <;> module

end w357961.w080701.w771964
