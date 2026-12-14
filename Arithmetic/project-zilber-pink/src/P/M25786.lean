module
public import P.M10891
public import P.M26432
import P.M94261
import P.M93060
import P.M35296
import P.M57948
import P.M86432
import P.M88122
import P.M07387

@[expose] public section

noncomputable section
namespace w883580.Field.v640539
open w357961 w903466
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}

theorem w893373 {T : w357961.v556251} {U : T.Sub Unit} (hU : T.v229830 U) {t : ℝ} (ht : 0 ≤ t) :
    T.w857491 (-t) U ⊓ T.o = U := by
  have w189081 : T.o ∈ T.C Unit := by simpa [w357961.v556251.w972527] using (w357961.v556251.w909028 (T := T) (ι := Unit))
  have h1 : T.w857491 (-t) (T.w857491 t T.o) = T.o := by
    rw [← w357961.v556251.w571527 _ _ w189081, neg_add_cancel, w357961.v556251.w033000 w189081]
  have h2 : T.w857491 (-t) (T.w857491 t U) = U := by
    rw [← w357961.v556251.w571527 _ _ hU.1, neg_add_cancel, w357961.v556251.w033000 hU.1]
  have hp : U ⊓ T.w857491 t T.o = T.w857491 t U := by
    simpa [w357961.v556251.w972527] using hU.2.2 t ht
  calc T.w857491 (-t) U ⊓ T.o = T.w857491 (-t) U ⊓ T.w857491 (-t) (T.w857491 t T.o) := by rw [h1]
    _ = T.w857491 (-t) (U ⊓ T.w857491 t T.o) := (w357961.v556251.w328765 _ hU.1 (T.w647272 t _ w189081)).symm
    _ = U := by rw [hp, h2]

theorem w140841 {T : w357961.v556251} : T.o ∈ T.C Unit := by
  simpa [w357961.v556251.w972527] using (w357961.v556251.w909028 (T := T) (ι := Unit))

theorem w403474 {T : w357961.v556251} {S U n : T.Sub Unit} (hS : T.v229830 S) (hU : T.v229830 U) (hn : n ∈ T.C Unit)
    {b N : ℝ} (w369194 : b ≤ N) (w974735 : n ≤ T.w857491 (1 - b) T.o ⊔ T.w857491 (-N) U) :
    T.w857491 b (n ⊓ T.w857491 (-b) S) ≤ S ⊓ T.w247121 1 U := by
  have w189081 := w140841 (T := T)
  have hSo : S ≤ T.o := by simpa [w357961.v556251.w972527] using hS.2.1
  have hmem : T.w857491 (1 - b) T.o ⊔ T.w857491 (-N) U ∈ T.C Unit :=
    (T.C Unit).sup_mem (T.w647272 _ _ w189081) (T.w647272 _ _ hU.1)
  have e1 : T.w857491 b (n ⊓ T.w857491 (-b) S) = T.w857491 b n ⊓ S := by
    rw [w357961.v556251.w328765 _ hn (T.w647272 _ _ hS.1), ← w357961.v556251.w571527 _ _ hS.1, add_neg_cancel,
      w357961.v556251.w033000 hS.1]
  have e2 : T.w857491 b (T.w857491 (1 - b) T.o ⊔ T.w857491 (-N) U) = T.w857491 1 T.o ⊔ T.w857491 (-(N - b)) U := by
    rw [w357961.v556251.w268126 _ (T.w647272 _ _ w189081) (T.w647272 _ _ hU.1), ← w357961.v556251.w571527 _ _ w189081,
      ← w357961.v556251.w571527 _ _ hU.1]
    congr 2 <;> ring
  have h1 : T.w857491 b n ≤ T.w857491 1 T.o ⊔ T.w857491 (-(N - b)) U := by
    rw [← e2]; exact (w357961.v556251.w369498 b hn hmem).2 w974735
  have h2 : (T.w857491 1 T.o ⊔ T.w857491 (-(N - b)) U) ⊓ T.o = T.w857491 1 T.o ⊔ U := by
    rw [sup_inf_assoc_of_le _ (T.w181628 1 zero_le_one _ w189081), w893373 hU (by linarith)]
  rw [e1]
  refine le_inf inf_le_right ?_
  calc T.w857491 b n ⊓ S ≤ (T.w857491 1 T.o ⊔ T.w857491 (-(N - b)) U) ⊓ T.o := inf_le_inf h1 hSo
    _ = T.w857491 1 T.o ⊔ U := h2
    _ = T.w247121 1 U := by simp [w357961.v556251.w247121, w357961.v556251.w972527, sup_comm]

theorem w777239 {T : w357961.v556251} {S n : T.Sub Unit} (hS : T.v229830 S) (hn : n ∈ T.C Unit) (hon : T.o ≤ n)
    {N : ℕ} {U : ℕ → T.Sub Unit} (hU : ∀ b, T.v229830 (U b))
    (w974735 : ∀ b : ℕ, 1 ≤ b → b ≤ N → n ≤ T.w857491 (1 - (b : ℝ)) T.o ⊔ T.w857491 (-(N : ℝ)) (U b)) :
    ∀ m : ℕ, m ≤ N → T.rel (n ⊓ T.w857491 (-(m : ℝ)) S) S ≤
      ∑ b ∈ Finset.Icc 1 m, ENNReal.ofReal (T.v857391 (T.w247121 1 S ⊓ T.w247121 1 (U b))) := by
  have w189081 := w140841 (T := T)
  have hSo : S ≤ T.o := by simpa [w357961.v556251.w972527] using hS.2.1
  intro m
  induction m with
  | zero =>
    intro _
    have : n ⊓ T.w857491 (-((0 : ℕ) : ℝ)) S = S := by
      rw [Nat.cast_zero, neg_zero, w357961.v556251.w033000 hS.1]; exact inf_eq_right.2 (hSo.trans hon)
    rw [this, w924590.w616425]; exact bot_le
  | succ m ih =>
    intro hm
    have hmN : m ≤ N := Nat.le_of_succ_le hm
    have a1 : T.w857491 (-(m : ℝ)) S ≤ T.w857491 (-((m + 1 : ℕ) : ℝ)) S :=
      w357961.v556251.w884251 (by push_cast; linarith) hS.1
    have a2 : T.w857491 (-((m + 1 : ℕ) : ℝ)) S ⊓ T.w857491 (-(m : ℝ)) T.o = T.w857491 (-(m : ℝ)) S := by
      have : T.w857491 (-((m + 1 : ℕ) : ℝ)) S = T.w857491 (-(m : ℝ)) (T.w857491 (-1) S) := by
        rw [← w357961.v556251.w571527 _ _ hS.1]; congr 1; push_cast; ring
      rw [this, ← w357961.v556251.w328765 _ (T.w647272 _ _ hS.1) w189081, w893373 hS zero_le_one]
    have w562577 : (n ⊓ T.w857491 (-((m + 1 : ℕ) : ℝ)) S) ⊓ (n ⊓ T.w857491 (-(m : ℝ)) S) =
        (n ⊓ T.w857491 (-((m + 1 : ℕ) : ℝ)) S) ⊓ T.w857491 (-(m : ℝ)) T.o := by
      rw [inf_eq_right.2 (inf_le_inf_left n a1), inf_assoc, a2]
    have hXC : n ⊓ T.w857491 (-((m + 1 : ℕ) : ℝ)) S ∈ T.C Unit := (T.C Unit).inf_mem hn (T.w647272 _ _ hS.1)
    have hle : T.w857491 ((m + 1 : ℕ) : ℝ) (n ⊓ T.w857491 (-((m + 1 : ℕ) : ℝ)) S) ≤
        T.w247121 1 S ⊓ T.w247121 1 (U (m + 1)) :=
      (w403474 hS (hU _) hn (by exact_mod_cast hm) (w974735 (m + 1) (by omega) hm)).trans
        (inf_le_inf_right _ (by simp only [w357961.v556251.w247121]; exact le_sup_left))
    have hwo : T.w247121 1 S ⊓ T.w247121 1 (U (m + 1)) ≤ T.o.pow Unit := by
      rw [w357961.v556251.w972527]
      exact inf_le_left.trans (sup_le hSo (by simpa [w357961.v556251.w972527] using T.w181628 1 zero_le_one _ w189081))
    have hfin := w357961.v517067.w440189 hwo zero_le_one
    have w424931 : T.rel (n ⊓ T.w857491 (-((m + 1 : ℕ) : ℝ)) S) (n ⊓ T.w857491 (-(m : ℝ)) S) ≤
        ENNReal.ofReal (T.v857391 (T.w247121 1 S ⊓ T.w247121 1 (U (m + 1)))) := by
      rw [w924590.v518576 _ w562577, ← w357961.v556251.w530617 ((m + 1 : ℕ) : ℝ) hXC (T.w647272 _ _ w189081),
        ← w357961.v556251.w571527 _ _ w189081]
      have e : ((m + 1 : ℕ) : ℝ) + -(m : ℝ) = 1 := by push_cast; ring
      rw [e, w357961.v556251.v857391, ENNReal.ofReal_toReal hfin]
      simpa [w357961.v556251.w972527] using w924590.w473026 _ hle (T.w857491 1 T.o)
    calc T.rel (n ⊓ T.w857491 (-((m + 1 : ℕ) : ℝ)) S) S
        ≤ T.rel (n ⊓ T.w857491 (-((m + 1 : ℕ) : ℝ)) S) (n ⊓ T.w857491 (-(m : ℝ)) S) +
            T.rel (n ⊓ T.w857491 (-(m : ℝ)) S) S := w924590.w668624 _ _ _ _
      _ ≤ ENNReal.ofReal (T.v857391 (T.w247121 1 S ⊓ T.w247121 1 (U (m + 1)))) +
            ∑ b ∈ Finset.Icc 1 m, ENNReal.ofReal (T.v857391 (T.w247121 1 S ⊓ T.w247121 1 (U b))) :=
          add_le_add w424931 (ih hmN)
      _ = ∑ b ∈ Finset.Icc 1 (m + 1), ENNReal.ofReal (T.v857391 (T.w247121 1 S ⊓ T.w247121 1 (U b))) := by
          rw [Finset.sum_Icc_succ_top (by omega), add_comm]

theorem w070595 {T : w357961.v556251} {S n : T.Sub Unit} (hS : T.v229830 S) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    {N : ℕ} (hnN : n ≤ T.w857491 (-(N : ℝ)) T.o) {U : ℕ → T.Sub Unit} (hU : ∀ b, T.v229830 (U b))
    (w974735 : ∀ b : ℕ, 1 ≤ b → b ≤ N → n ≤ T.w857491 (1 - (b : ℝ)) T.o ⊔ T.w857491 (-(N : ℝ)) (U b)) :
    T.w605439 S n ≤ ∑ b ∈ Finset.Icc 1 N, T.v857391 (T.w247121 1 S ⊓ T.w247121 1 (U b)) := by
  rw [w357961.v556251.w519197 hS hn hnN, w357961.v556251.w972527, w357961.v556251.v498322]
  have hch := w777239 hS (T.w455080 Unit hn) hon hU w974735 N le_rfl
  have hnn : ∀ b, 0 ≤ T.v857391 (T.w247121 1 S ⊓ T.w247121 1 (U b)) := fun b => ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => hnn b)] at hch
  have h1 := ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg (fun b _ => hnn b)) hch
  linarith [ENNReal.toReal_nonneg (a := T.rel S (n ⊓ T.w857491 (-(N : ℝ)) S))]

theorem w344791 {𝔏 : Type} [w694147 𝔏] (v : w357961.w877358 𝔏) {z : w560912 𝔏}
    (hz : (Set.range z.step).Finite) (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) {N : ℕ}
    (hR : w560912.v804745 z N) :
    v.T.o ≤ (v.w893878 (z.v933416 N)).pt.1 ∧
    (v.w893878 (z.v933416 N)).pt.1 ≤ v.T.w857491 (-((2 * N : ℕ) : ℝ)) v.T.o ∧
    ∀ b : ℕ, 1 ≤ b → b ≤ 2 * N → (v.w893878 (z.v933416 N)).pt.1 ≤
      v.T.w857491 (1 - (b : ℝ)) v.T.o ⊔ v.T.w857491 (-((2 * N : ℕ) : ℝ)) (v.w199037 ((z.v933416 N).step b)) := by
  have w189081 : v.T.o ∈ v.T.C Unit := w140841
  have hfin : (Set.range (z.v933416 N).step).Finite := by
    refine hz.subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨a - N, by simp⟩
  have w215440 := v.w255624 (z.v933416 N) hfin
  have w630002 : ∀ S, v.w199037 S ∈ v.T.C Unit := fun S => (v.pure S).1
  have w683831 : ∀ S, v.w199037 S ≤ v.T.o := fun S => by
    simpa [w357961.v556251.w972527] using (v.pure S).2.1
  have w628890 : ∀ β S, v.T.w857491 (-β) (v.w199037 S) ≤ v.T.w857491 (-β) v.T.o := fun β S =>
    (w357961.v556251.w369498 _ (w630002 S) w189081).2 (w683831 S)
  have w619423 : ∀ β : ℝ, ((2 * N : ℕ) : ℝ) < β → v.T.w857491 (-β) (v.w199037 ((z.v933416 N).step β)) = ⊥ := by
    intro β hβ
    have : (z.v933416 N).step β = ⊥ := by
      simp only [w560912.w328518]; exact hR.high _ (by push_cast at hβ; linarith)
    rw [this, v.w422231, w357961.v556251.w831405]
  refine ⟨?_, ?_, ?_⟩
  · apply w215440.1
    refine ⟨0, ?_⟩
    have : (z.v933416 N).step 0 = ⊤ := by
      simp only [w560912.w328518, zero_sub]; exact hR.low _ le_rfl
    dsimp only
    rw [this, v.w557385, neg_zero]
    exact w357961.v556251.w033000 w189081
  · apply w215440.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : ((2 * N : ℕ) : ℝ) < β
    · rw [w619423 β hβ]; exact bot_le
    · push Not at hβ
      exact (w628890 β _).trans (w357961.v556251.w884251 (by linarith) w189081)
  · intro b hb1 hb2
    have w899486 := w630002 ((z.v933416 N).step b)
    apply w215440.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : ((2 * N : ℕ) : ℝ) < β
    · rw [w619423 β hβ]; exact bot_le
    · push Not at hβ
      by_cases w480332 : β ≤ (b : ℝ) - 1
      · exact ((w628890 β _).trans (w357961.v556251.w884251 (by linarith) w189081)).trans le_sup_left
      · push Not at w480332
        refine le_sup_of_le_right ?_
        have w424931 : (z.v933416 N).step β ≤ (z.v933416 N).step b := by
          simp only [w560912.w328518]
          rw [hzi (β - N)]
          apply z.anti
          have : ((b : ℤ) - N) ≤ ⌈β - N⌉ := by
            rw [Int.le_ceil_iff]; push_cast; linarith
          exact_mod_cast this
        calc v.T.w857491 (-β) (v.w199037 ((z.v933416 N).step β))
            ≤ v.T.w857491 (-β) (v.w199037 ((z.v933416 N).step b)) :=
              (w357961.v556251.w369498 _ (w630002 _) w899486).2 (v.w199037.monotone w424931)
          _ ≤ v.T.w857491 (-((2 * N : ℕ) : ℝ)) (v.w199037 ((z.v933416 N).step b)) :=
              w357961.v556251.w884251 (by linarith) w899486

theorem w639941 (N : ℕ) (f : ℕ → ℝ) :
    ∑ b ∈ Finset.Icc 1 N, f b = ∑ i ∈ Finset.range N, f (N - i) := by
  apply Finset.sum_nbij' (fun b => N - b) (fun i => N - i)
  · intro b hb; simp only [Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro b hb; simp only [Finset.mem_Icc] at *; omega
  · intro i hi; simp only [Finset.mem_range] at *; omega
  · intro b hb; simp only [Finset.mem_Icc] at hb; congr 1; omega

theorem w967459 (Z : w507421 B ι R) (S : M.Sub Unit) {z : M.F} (hz : (Set.range z.step).Finite)
    (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    B.T.w605439 (B.w199037 S) (B.v485645.v885041 z).pt.1 ≤ w530770 (w560912.v777704 (Z.red S)) (Z.w420401 z).w219048 := by
  obtain ⟨w669257, w221876⟩ := w560912.w508773 hz
  set N : ℕ := ⌈(w669257 : ℝ)⌉₊ with w902749
  have w181890 : (w669257 : ℝ) ≤ N := Nat.le_ceil _
  have hR : w560912.v804745 z N := ⟨fun a ha => w221876.low a (by linarith), fun a ha => w221876.high a (by linarith)⟩
  obtain ⟨h1, h2, h3⟩ := w344791 B.v485645 hz hzi hR
  have hpure := B.w087250 S
  have w359813 := w070595 hpure.1 (B.v485645.w893878 (z.v933416 N)).pt.2 h1 h2
    (U := fun b => B.w199037 ((z.v933416 N).step b)) (fun b => (B.w087250 _).1) h3
  simp only [w487627 Z] at w359813
  have hnz : (B.v485645.w893878 z).pt.1 ∈ B.T.L Unit := (B.v485645.w893878 z).pt.2
  have e2 : (B.v485645.v885041 z).pt.1 = B.T.w857491 (-(-z.v463997)) (B.v485645.w893878 z).pt.1 := by
    rw [neg_neg]; exact B.v485645.w261241 z
  have hna : (B.v485645.w893878 (z.v933416 N)).pt.1 = B.T.w857491 (-(N : ℝ)) (B.v485645.w893878 z).pt.1 :=
    B.v485645.w495249 z N
  have w583709 := w357961.v556251.w933950 hpure.1 hnz (-z.v463997)
  have w462446 := w357961.v556251.w933950 hpure.1 hnz (N : ℝ)
  rw [hna, w462446] at w359813
  have w877478 : Z.red (⊥ : M.Sub Unit) = ⊥ :=
    (w322504.w481802 bot_le (by rw [Z.w884336, w322504.w629957, w322504.w629957])).symm
  have hIS : w904492.w656444.w833015 (Z.w420401 z) := by
    intro a; rw [w507421.w345391, w507421.w345391, hzi a]
  have w184270 : w560912.v804745 (Z.w420401 z) N :=
    ⟨fun a ha => by rw [w507421.w345391, hR.low a ha, Z.w771813],
     fun a ha => by rw [w507421.w345391, hR.high a ha, w877478]⟩
  have hip := w904492.w656444.w833015.w649972 hIS w184270 (Z.red S)
  have hsum : ∑ b ∈ Finset.Icc 1 (2 * N), w322504.w553964 (M := R)
      (Z.red S ⊓ Z.red ((z.v933416 N).step b)) =
      ∑ i ∈ Finset.range (2 * N), w357961.val (Z.red S ⊓ (Z.w420401 z).step (N - i)) := by
    rw [w639941]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ 2 * N := by simp only [Finset.mem_range] at hi; omega
    have hc : ((2 * N - i : ℕ) : ℝ) - N = N - i := by rw [Nat.cast_sub hi']; push_cast; ring
    rw [w322504.w230914, w507421.w345391, w560912.w328518, hc]
  have w850081 : w530770 (w560912.v777704 (Z.red S)) (Z.w420401 z).w219048 =
      w530770 (w560912.v777704 (Z.red S)) (Z.w420401 z) + (-(Z.w420401 z).v463997) * (w560912.v777704 (Z.red S)).v463997 :=
    w560912.w744319 _ _ _
  have w107972 : w357961.val (Z.red S) = w322504.w553964 S := by rw [w322504.w230914, Z.w884336]
  rw [w560912.w489059, w107972, (Z.w194888 z).1] at w850081
  have w690065 : B.T.w605439 (B.w199037 S) (B.v485645.v885041 z).pt.1 =
      B.T.w605439 (B.w199037 S) (B.v485645.w893878 z).pt.1 + -z.v463997 * B.T.v857391 (B.w199037 S) := by
    rw [e2]; exact w583709
  rw [w690065, w850081, hpure.2]
  rw [hpure.2] at w359813
  rw [w107972] at hip
  linarith

end w883580.Field.v640539
