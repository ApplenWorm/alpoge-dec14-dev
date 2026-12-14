module
public import P.M55962
public import P.M24769

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace w357961.w145762
open v747052 v747052.Sub
universe u
variable {R : Type} [CommRing R] {M : w924590.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w314374 {f g : ℕ → ℝ≥0∞} (hf : Antitone f) (hg : Antitone g) (q : ℕ)
    (h : ∀ n, q ≤ n → f n = g n) : ⨅ n, f n = ⨅ n, g n := by
  rw [← hf.iInf_nat_add q, ← hg.iInf_nat_add q]
  exact iInf_congr fun n => h _ (Nat.le_add_left q n)

variable (M) in
def v725453 (A B : ℕ → M.tov747052.Sub ι) : ℝ≥0∞ := ⨆ q, ⨅ q', M.rel (A q') (B q)

variable {A B C : ℕ → M.tov747052.Sub ι}

theorem w249909 (h : ∀ q, ∃ q', A q' ≤ B q) : v725453 M A B = 0 :=
  nonpos_iff_eq_zero.1 (iSup_le fun q => let ⟨q', hq⟩ := h q; (iInf_le _ q').trans (M.w644840 hq).le)

theorem w698972 {A' B' : ℕ → M.tov747052.Sub κ} (hA : Antitone A) (hA' : Antitone A')
    (h : ∀ q q', q ≤ q' → M.rel (A q') (B q) = M.rel (A' q') (B' q)) : v725453 M A B = v725453 M A' B' :=
  iSup_congr fun q => w314374 (fun _ _ h => M.w473026 (hA h) _)
    (fun _ _ h => M.w473026 (hA' h) _) q (h q)

theorem w456071 (A B C : ℕ → M.tov747052.Sub ι) : v725453 M A C ≤ v725453 M A B + v725453 M B C := by
  refine iSup_le fun q => ?_
  calc ⨅ n, M.rel (A n) (C q) ≤ ⨅ q', (v725453 M A B + M.rel (B q') (C q)) := le_iInf fun q' =>
        (iInf_mono fun n => M.w668624 _ (B q') _).trans <| ENNReal.iInf_add.ge.trans <|
          add_le_add (le_iSup (fun q => ⨅ n, M.rel (A n) (B q)) q') le_rfl
    _ = v725453 M A B + ⨅ q', M.rel (B q') (C q) := ENNReal.add_iInf.symm
    _ ≤ _ := by gcongr; exact le_iSup (fun q => ⨅ q', M.rel (B q') (C q)) q

theorem w969921 (hA : Antitone A) (hB : Antitone B) (hC : Antitone C) (hCB : ∀ q, C q ≤ B q)
    (hBA : ∀ q, B q ≤ A q) : v725453 M A C = v725453 M A B + v725453 M B C := by
  refine le_antisymm (w456071 A B C) ?_
  unfold v725453
  refine (ENNReal.iSup_add_iSup_of_monotone
    (fun _ _ h => iInf_mono fun n => M.w895721 (A n) (hB h))
    (fun _ _ h => iInf_mono fun n => M.w895721 (B n) (hC h))).trans_le
    (iSup_mono fun q => le_iInf fun q' => ?_)
  have split : M.rel (A (max q q')) (C q) =
      M.rel (A (max q q')) (B q) + M.rel (A (max q q') ⊓ B q) (C q) := by
    rw [← M.w961613 _ (C q), M.rel_add (inf_le_inf_left _ (hCB q)) inf_le_left, M.w961613]
    congr 1
    exact M.v518576 (by
      rw [inf_eq_right.2 (inf_le_inf_left _ (hCB q)), inf_assoc, inf_eq_right.2 (hCB q)])
  refine le_trans ?_ (M.w473026 (hA (le_max_right q q')) _)
  rw [split]
  exact add_le_add (iInf_le _ _)
    ((iInf_le _ _).trans (M.w473026 (le_inf (hBA _) (hB (le_max_left q q'))) _))

variable {P : ℕ → M.tov747052.Sub Unit} (hP : Antitone P)

theorem w066950 : w433160 (v956908 hP) fun S T => v725453 M (tow hP S) (tow hP T) where
  w644840 h := w249909 fun q => ⟨q, w439133 hP h q⟩
  w961613 S T := by
    have hS := (w745775 hP S).anti
    rw [funext (w375624 hP S T)]
    exact w698972 hS hS fun q q' h => M.v518576 (by rw [← inf_assoc, inf_eq_left.2 (hS h)])
  rel_add hCB hBA := w969921 (w745775 hP _).anti (w745775 hP _).anti (w745775 hP _).anti
    (w439133 hP hCB) (w439133 hP hBA)
  rel_map t S T := by
    have hS := (w745775 hP S).anti
    have hT := (w745775 hP T).anti
    rw [funext (w819820 hP t S T), funext (w241576 hP t T)]
    refine (w698972 hS (fun _ _ h => sup_le_sup (v747052.Sub.v146988 t (hS h)) (hT h))
      fun q q' h => ?_).symm
    rw [← M.rel_map, M.w899563, ← M.w513545 (hT h), sup_comm]

variable (M P) in
structure v208099 where
  N : w961244.{u} R
  lim : ∀ {ι : Type} [Fintype ι], (ℕ → M.tov747052.Sub ι) → N.tov747052.Sub ι
  rel : ∀ {ι} [Fintype ι] {A B : ℕ → M.tov747052.Sub ι}, Antitone A → Antitone B →
    N.rel (lim A) (lim B) = v725453 M A fun q => B q ⊔ (P q).pow ι
  bot : ∀ ι [Fintype ι], lim (fun _ => (⊥ : M.tov747052.Sub ι)) = ⊥
  sup : ∀ {ι} [Fintype ι] {A B : ℕ → M.tov747052.Sub ι}, Antitone A → Antitone B →
    lim (fun q => A q ⊔ B q) = lim A ⊔ lim B
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A : ℕ → M.tov747052.Sub ι}, Antitone A →
    lim (fun q => (A q).map t) = (lim A).map t
  inf : ∀ {ι} [Fintype ι] {A B : ℕ → M.tov747052.Sub ι}, w505237 P A → w505237 P B →
    lim (fun q => A q ⊓ B q) = lim A ⊓ lim B
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B : ℕ → M.tov747052.Sub κ}, w505237 P B →
    lim (fun q => (B q).v663963 t) = (lim B).v663963 t

open Classical in
def mk' (A : ℕ → M.tov747052.Sub ι) : (v956908 hP).Sub ι := if h : Antitone A then mk hP A h else ⊥

theorem w325680 (hA : Antitone A) : (mk' hP A).1 = w122806 P A := by
  simp only [mk', hA, dite_true]
  rfl

omit [Fintype κ] in
private theorem w825815 {S : (v956908 hP).Sub ι} (hA : Antitone A) (h : w122806 P A = S.1) : mk' hP A = S :=
  Subtype.ext ((w325680 hP hA).trans h)

include hP in
theorem v153612 : Nonempty (v208099 M P) := by
  obtain ⟨N, φ, hφ⟩ := (w924590.v376620 (v956908 hP) _ (w066950 hP)).w149056
  refine ⟨⟨N, fun A => φ.app _ (mk' hP A), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro ι _ A B hA hB
    rw [hφ]
    show v725453 M (tow hP (mk' hP A)) (tow hP (mk' hP B)) = _
    rw [funext (w239539 hP (w325680 hP hA).symm), funext (w239539 hP (w325680 hP hB).symm)]
    refine w698972 (w518117 hP hA).anti hA fun q q' h => ?_
    rw [sup_comm (A q'), M.w513545 ((v747052.Sub.w671133 (hP h)).trans le_sup_right)]
  · intro ι _
    rw [w825815 (S := ⊥) hP antitone_const (w123403 P), BotHomClass.map_bot]
  · intro ι _ A B hA hB
    rw [w825815 (S := mk' hP A ⊔ mk' hP B) hP (show Antitone fun q => A q ⊔ B q from hA.sup hB)
      (by rw [w499040, ← w325680 hP hA, ← w325680 hP hB]; rfl), SupHomClass.map_sup]
  · intro ι κ _ _ t A hA
    rw [w825815 (S := (mk' hP A).map t) hP (fun _ _ h => v747052.Sub.v146988 t (hA h))
      (by rw [w177720, ← w325680 hP hA]; rfl), φ.w169061]
  · intro ι _ A B hA hB
    rw [w825815 (S := mk' hP A ⊓ mk' hP B) hP (hA.v467638 hB).anti
      (by rw [w175940 hA hB, ← w325680 hP hA.anti, ← w325680 hP hB.anti]; rfl), InfHomClass.map_inf]
  · intro ι κ _ _ t B hB
    rw [w825815 (S := (mk' hP B).v663963 t) hP (hB.v663963 t).anti
      (by rw [w002384 t hB, ← w325680 hP hB.anti]; rfl), φ.w884161]

namespace v208099
variable (r : v208099 M P)

theorem v414092 (hA : Antitone A) (hB : Antitone B)
    (h : ∀ q, Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0)) : r.lim A ≤ r.lim B :=
  r.N.strict <| (r.rel hA hB).trans <|
    nonpos_iff_eq_zero.1 (iSup_le fun q => ge_of_tendsto' (h q) fun q' => iInf_le _ q')

theorem w232893 (hA : Antitone A) (hB : Antitone B) (h : r.lim A ≤ r.lim B) (q : ℕ) :
    Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0) := by
  rw [← ENNReal.iSup_eq_zero.1 ((r.rel hA hB).symm.trans (r.N.w644840 h)) q]
  exact tendsto_atTop_iInf fun _ _ h => M.w473026 (hA h) _

theorem v240377 (hA : Antitone A) (hB : Antitone B) (h : ∀ q, ∃ q', A q' ≤ B q ⊔ (P q).pow ι) :
    r.lim A ≤ r.lim B := r.N.strict ((r.rel hA hB).trans (w249909 h))

theorem mono (hA : Antitone A) (hB : Antitone B) (h : ∀ q, A q ≤ B q) : r.lim A ≤ r.lim B :=
  r.v240377 hA hB fun q => ⟨q, (h q).trans le_sup_left⟩

theorem w306640 (hA : Antitone A) (hB : Antitone B) (n : ℕ) (h : ∀ q, n ≤ q → A q = B q) :
    r.lim A = r.lim B :=
  le_antisymm (r.v240377 hA hB fun q => ⟨max n q, ((h _ (le_max_left n q)).le.trans
      (hB (le_max_right n q))).trans le_sup_left⟩)
    (r.v240377 hB hA fun q => ⟨max n q, ((h _ (le_max_left n q)).ge.trans
      (hA (le_max_right n q))).trans le_sup_left⟩)

include hP in
theorem w914642 (hA : Antitone A) : r.lim (fun q => A q ⊔ (P q).pow ι) = r.lim A :=
  le_antisymm (r.v240377 (w518117 hP hA).anti hA fun q => ⟨q, le_rfl⟩)
    (r.mono hA (w518117 hP hA).anti fun _ => le_sup_left)
end v208099

end w357961.w145762
