module

public import P.M25942
public import P.M72677
import P.M87874

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w357961.w560388.w779380.w786309
open w322504 v747052

section Cube
variable {B : Type} [Fintype B]
def w778835 (B : Type) (x y : ℝ) : Set (B → ℝ) := Set.pi Set.univ fun _ => Set.Icc x y

omit [Fintype B] in
theorem w226348 {x y : ℝ} {v : B → ℝ} : v ∈ w778835 B x y ↔ ∀ β, x ≤ v β ∧ v β ≤ y :=
  Set.mem_univ_pi.trans <| forall_congr' fun _ => Set.mem_Icc

theorem w790866 (x y : ℝ) : MeasurableSet (w778835 B x y) :=
  .univ_pi fun _ => measurableSet_Icc

theorem w884361 {x y : ℝ} (h : x ≤ y) : volume.real (w778835 B x y) = (y - x) ^ Fintype.card B := by
  simp [w778835, measureReal_def, Set.pi_univ_Icc, Real.volume_Icc_pi_toReal fun _ => h]
end Cube

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : w342987 dep)

abbrev w484530 (β : w846893.v973332 dep) : ℝ := (S.p : ℝ) ^ β.1.2

theorem w738275 (β : w846893.v973332 dep) : 1 ≤ w484530 S β :=
  one_le_pow₀ (by exact_mod_cast S.hp.out.one_lt.le)

theorem v582706 : 100 * Fintype.card (w846893.v973332 dep) * S.P.ε + 100 * S.P.ε ≤ 1 := by
  linarith [S.ok.w421817]

theorem w281221 : 0 ≤ Fintype.card (w846893.v973332 dep) * S.P.ε := by
  have := S.ok.ε_pos; positivity

theorem w421817 : S.P.ε ≤ 1 / 100 := by
  linarith [v582706 S, w281221 S]

theorem w400163 : 100 * S.P.Δ ≤ S.P.N := by
  nlinarith [w421817 S, S.w161285, S.ok.w339360]

theorem w576525 {t d : w846893.v973332 dep → ℕ} (h : d ∈ S.v015092 t) (β : w846893.v973332 dep) :
    t β / w484530 S β ≤ S.w726233 d β ∧ S.w726233 d β < t β / w484530 S β + 1 := by
  obtain ⟨h₁, h₂⟩ := S.w101330.1 h β
  refine ⟨h₁, h₂.trans_le ?_⟩
  rw [add_div]
  gcongr
  exact div_le_one_of_le₀ (w738275 S β) (by positivity)

def w114254 (a : ℝ) : Set (w846893.v973332 dep → ℕ) := ⋃ t ∈ v205952 (w484530 S) a S.P.Δ, S.v015092 t

variable {S} {a : ℝ}

theorem w918611 {d : w846893.v973332 dep → ℕ} (h : d ∈ w114254 S a)
    (β : w846893.v973332 dep) :
    a ≤ S.w726233 d β ∧ S.w726233 d β < a + S.P.Δ + 1 := by
  obtain ⟨t, ht, hd⟩ := Set.mem_iUnion₂.1 h
  have := (v185704 (w738275 S)).1 ht β
  have := w576525 S hd β
  constructor <;> linarith

theorem w010258 {d : w846893.v973332 dep → ℕ}
    (h : ∀ β, a + 1 ≤ S.w726233 d β ∧ S.w726233 d β < a + S.P.Δ) :
    d ∈ w114254 S a := by
  have own : d ∈ S.v015092 fun β => d β / S.p ^ S.w396367 := fun _ => rfl
  refine Set.mem_iUnion₂.2 ⟨_, (v185704 (w738275 S)).2 fun β => ?_, own⟩
  have := w576525 S own β
  have := h β
  constructor <;> linarith

theorem w429242 {Z : S.m.N.Sub Unit} (h : S.m.a.G.v897839 Z) :
    w553964 (Z ⊓ S.m.a.G.v121055 (w114254 S a)) = ∑ t ∈ v205952 (w484530 S) a S.P.Δ, w553964 (Z ⊓ S.v382616 t) :=
  h.w475361 _ _ fun _ _ _ _ ne => Set.disjoint_left.2 fun _ h₁ h₂ =>
    ne <| funext fun β => (h₁ β).symm.trans (h₂ β)

theorem w570403 {E : Set (v080436 (w846893.v973332 dep))} (hE : MeasurableSet E) :
    w553964 (S.X.C.cell E) = (w733344 (w957165 dep) S.κ).real E := by
  rw [← S.X.law, ← S.X.C.w950659 E hE, w230914]

theorem w956748 : S.m.a.G.v121055 (w114254 S a) ≤
    S.m.lift (S.X.C.cell (S.P.w533395 (w778835 _ (a - 2) (a + S.P.Δ + 3)))) := by
  refine S.m.a.G.v796781 fun d hd => (S.m.w389415 d).trans <| S.m.mono <| S.X.C.w872841 ?_
    (S.P.w809042 (w790866 _ _)) <| LE.le.eventuallySubset fun ω hω =>
      ⟨hω.1.1, w226348.2 fun β => ?_⟩
  · simp only [Set.ofPred_forall]
    exact S.P.w041753.inter <| .iInter fun β => measurableSet_le
      (((measurable_pi_apply β).comp S.P.w880542).sub_const _).abs measurable_const
  · have := abs_le.1 (hω.2 β)
    have := w918611 hd β
    constructor <;> linarith

theorem w595670 : S.m.lift (S.X.C.cell (S.P.w533395 (w778835 _ (a + 3) (a + S.P.Δ - 3)))) ≤
    S.m.a.G.v121055 (w114254 S a) := by
  refine (S.m.w905240 _ (S.P.w809042 (w790866 _ _))).trans <|
    S.m.a.G.w020777 fun d ⟨ω, hω, hd⟩ _ => w010258 fun β => ?_
  have := abs_le.1 (hd β)
  have := w226348.1 hω.1.2 β
  constructor <;> linarith

theorem w311773 (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    S.P.w533395 (w778835 (w846893.v973332 dep) (a + 3) (a + S.P.Δ - 3)) ⊆ S.P.w682062 := by
  refine fun ω hω => ⟨hω.1, fun β => ?_⟩
  have := hω.1 β
  have := w226348.1 hω.2 β
  simp only [w478944.y, w340883] at *
  constructor <;> linarith [S.w360961, S.ok.w492416, S.w161285]

theorem w442007 {E : Set (v080436 (w846893.v973332 dep))} (hE : MeasurableSet E)
    (h : E ⊆ S.P.w682062) :
    (w733344 (w957165 dep) S.κ).real E ≤ w553964 (S.m.lift (S.X.C.cell E)) := by
  have := S.m.w649978 (S.X.C.cell E)
  rwa [w207321.M, w207321.v436134, ← S.X.C.w391559 _ _ hE S.P.w352401,
    ← S.X.C.w391559 _ _ hE (S.P.w352401.diff S.P.w041753),
    (Set.inter_eq_left.2 fun ω hω β => ⟨((h hω).1 β).1, ((h hω).2 β).1⟩ : E ∩ S.P.w178482 = E),
    (Set.eq_empty_of_forall_notMem fun ω hω => hω.2.2 (h hω.1) : E ∩ (S.P.w178482 \ S.P.w682062) = ∅),
    S.X.C.w476128, w629957, sub_zero,
    w570403 hE] at this

theorem w534050 {E : Set (v080436 (w846893.v973332 dep))} (hE : MeasurableSet E) :
    w553964 (S.m.lift (S.X.C.cell E)) ≤
      (w733344 (w957165 dep) S.κ).real E +
        S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (w846893.v973332 dep)) := by
  linarith [S.m.w459166 (S.X.C.cell E), w168669 (inf_le_left : S.X.C.cell E ⊓ S.X.M S.P ≤ _),
    w847496 (S.X.C.cell E ⊓ S.X.v436134 S.P), w570403 (S := S) hE]

theorem w313364 (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    w553964 (S.m.a.G.v121055 (w114254 S a)) ≤
      (1 + (13 * Fintype.card (w846893.v973332 dep) + 1) * S.P.ε) *
        (S.P.r * S.P.Δ ^ Fintype.card (w846893.v973332 dep)) := by
  have := S.w360961
  have := S.ok.ε_pos
  have hb := v582706 S
  have := w281221 S
  have X : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (w846893.v973332 dep) :=
    mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have flat := (abs_le.1 (S.ok.w884229 (w778835 _ (a - 2) (a + S.P.Δ + 3)) (w790866 _ _)
    fun x hx β => by obtain ⟨h₁, h₂⟩ := w226348.1 hx β; constructor <;> linarith [w400163 S])).2
  rw [w884361 (by linarith), show a + S.P.Δ + 3 - (a - 2) = S.P.Δ + 5 by ring] at flat
  have side := v258087 (Δ := S.P.Δ) (s := 5) (n := Fintype.card (w846893.v973332 dep))
    (by linarith) (by norm_num) S.ok.ε_pos.le (by linarith [S.ok.w641148]) (by linarith)
  have len := (w168669 (w956748 (a := a))).trans
    (w534050 (S.P.w809042 (w790866 _ _)))
  have key : (1 + 10 * Fintype.card (w846893.v973332 dep) * S.P.ε) *
      (1 + 2 * Fintype.card (w846893.v973332 dep) * S.P.ε) + S.P.ε ^ 2 ≤
      1 + (13 * Fintype.card (w846893.v973332 dep) + 1) * S.P.ε := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left side (by nlinarith [S.ok.r_pos] :
    0 ≤ S.P.r * (1 + 10 * Fintype.card (w846893.v973332 dep) * S.P.ε)),
    mul_le_mul_of_nonneg_right key X]

theorem w805845 (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    (1 - (13 * Fintype.card (w846893.v973332 dep) + 1) * S.P.ε) *
        (S.P.r * S.P.Δ ^ Fintype.card (w846893.v973332 dep)) ≤
      w553964 (S.m.a.G.v121055 (w114254 S a)) := by
  have := S.w360961
  have := S.ok.ε_pos
  have hb := v582706 S
  have := w281221 S
  have X : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (w846893.v973332 dep) :=
    mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have flat := (abs_le.1 (S.ok.w884229 (w778835 _ (a + 3) (a + S.P.Δ - 3)) (w790866 _ _)
    fun x hx β => by obtain ⟨h₁, h₂⟩ := w226348.1 hx β; constructor <;> linarith [w400163 S])).1
  rw [w884361 (by linarith), show a + S.P.Δ - 3 - (a + 3) = S.P.Δ - 6 by ring] at flat
  have side := w648329 (Δ := S.P.Δ) (s := 6) (ε := S.P.ε)
    (Fintype.card (w846893.v973332 dep)) (by linarith) (by linarith)
    (by linarith [S.ok.w641148])
  have len := (w442007 (S.P.w809042 (w790866 _ _))
    (w311773 ha ha')).trans (w168669 (w595670 (a := a)))
  have key : 1 - (13 * Fintype.card (w846893.v973332 dep) + 1) * S.P.ε ≤
      (1 - 10 * Fintype.card (w846893.v973332 dep) * S.P.ε) *
        (1 - Fintype.card (w846893.v973332 dep) * S.P.ε) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left side (by nlinarith [S.ok.r_pos] :
    0 ≤ S.P.r * (1 - 10 * Fintype.card (w846893.v973332 dep) * S.P.ε)),
    mul_le_mul_of_nonneg_right key X]

end w357961.w560388.w779380.w786309
