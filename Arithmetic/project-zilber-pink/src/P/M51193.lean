module

public import P.M08952
import P.M35296
import P.M57948
import P.M86432
import P.M88122
import P.M07387

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal ENNReal
namespace w883580
open w357961 w903466

namespace v556251
variable {T : w357961.v556251}

theorem w893373 {U : T.Sub Unit} (hU : T.v229830 U) {t : ℝ} (ht : 0 ≤ t) : T.w857491 (-t) U ⊓ T.o = U := by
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

theorem w140841 : T.o ∈ T.C Unit := by
  simpa [w357961.v556251.w972527] using (w357961.v556251.w909028 (T := T) (ι := Unit))

theorem w403474 {S U n : T.Sub Unit} (hS : T.v229830 S) (hU : T.v229830 U) (hn : n ∈ T.C Unit) {b N : ℝ}
    (w369194 : b ≤ N) (w974735 : n ≤ T.w857491 (1 - b) T.o ⊔ T.w857491 (-N) U) :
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

theorem w777239 {S n : T.Sub Unit} (hS : T.v229830 S) (hn : n ∈ T.C Unit) (hon : T.o ≤ n) {N : ℕ}
    {U : ℕ → T.Sub Unit} (hU : ∀ b, T.v229830 (U b))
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
    have hle : T.w857491 ((m + 1 : ℕ) : ℝ) (n ⊓ T.w857491 (-((m + 1 : ℕ) : ℝ)) S) ≤ T.w247121 1 S ⊓ T.w247121 1 (U (m + 1)) :=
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

theorem w070595 {S n : T.Sub Unit} (hS : T.v229830 S) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) {N : ℕ}
    (hnN : n ≤ T.w857491 (-(N : ℝ)) T.o) {U : ℕ → T.Sub Unit} (hU : ∀ b, T.v229830 (U b))
    (w974735 : ∀ b : ℕ, 1 ≤ b → b ≤ N → n ≤ T.w857491 (1 - (b : ℝ)) T.o ⊔ T.w857491 (-(N : ℝ)) (U b)) :
    T.w605439 S n ≤ ∑ b ∈ Finset.Icc 1 N, T.v857391 (T.w247121 1 S ⊓ T.w247121 1 (U b)) := by
  rw [w357961.v556251.w519197 hS hn hnN, w357961.v556251.w972527, w357961.v556251.v498322]
  have hch := w777239 hS (T.w455080 Unit hn) hon hU w974735 N le_rfl
  have hnn : ∀ b, 0 ≤ T.v857391 (T.w247121 1 S ⊓ T.w247121 1 (U b)) := fun b => ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => hnn b)] at hch
  have h1 := ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg (fun b _ => hnn b)) hch
  linarith [ENNReal.toReal_nonneg (a := T.rel S (n ⊓ T.w857491 (-(N : ℝ)) S))]

end v556251

section Arith
variable {A : v746865}

theorem w234717 (P : Nat.Primes) {z : A.M.F} (hz : (Set.range z.step).Finite)
    (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) {R : ℕ} (hR : w560912.v804745 z R) :
    (A.pl P).T.o ≤ ((A.pl P).w893878 (z.v933416 R)).pt.1 ∧
    ((A.pl P).w893878 (z.v933416 R)).pt.1 ≤ (A.pl P).T.w857491 (-((2 * R : ℕ) : ℝ)) (A.pl P).T.o ∧
    ∀ b : ℕ, 1 ≤ b → b ≤ 2 * R → ((A.pl P).w893878 (z.v933416 R)).pt.1 ≤
      (A.pl P).T.w857491 (1 - (b : ℝ)) (A.pl P).T.o ⊔
        (A.pl P).T.w857491 (-((2 * R : ℕ) : ℝ)) (A.w199037 P ((z.v933416 R).step b)) := by
  have w189081 : (A.pl P).T.o ∈ (A.pl P).T.C Unit := v556251.w140841
  have hfin : (Set.range (z.v933416 R).step).Finite := by
    refine hz.subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨a - R, by simp⟩
  have w215440 := (A.pl P).w255624 (z.v933416 R) hfin
  have w630002 : ∀ S, (A.pl P).w199037 S ∈ (A.pl P).T.C Unit := fun S => ((A.pl P).pure S).1
  have w683831 : ∀ S, (A.pl P).w199037 S ≤ (A.pl P).T.o := fun S => by
    simpa [w357961.v556251.w972527] using ((A.pl P).pure S).2.1
  have w628890 : ∀ β S, (A.pl P).T.w857491 (-β) ((A.pl P).w199037 S) ≤ (A.pl P).T.w857491 (-β) (A.pl P).T.o := fun β S =>
    (w357961.v556251.w369498 _ (w630002 S) w189081).2 (w683831 S)
  have w619423 : ∀ β : ℝ, ((2 * R : ℕ) : ℝ) < β → (A.pl P).T.w857491 (-β) ((A.pl P).w199037 ((z.v933416 R).step β)) = ⊥ := by
    intro β hβ
    have : (z.v933416 R).step β = ⊥ := by
      simp only [w560912.w328518]; exact hR.high _ (by push_cast at hβ; linarith)
    rw [this, (A.pl P).w422231, w357961.v556251.w831405]
  refine ⟨?_, ?_, ?_⟩
  · apply w215440.1
    refine ⟨0, ?_⟩
    have : (z.v933416 R).step 0 = ⊤ := by
      simp only [w560912.w328518, zero_sub]; exact hR.low _ le_rfl
    dsimp only
    rw [this, (A.pl P).w557385, neg_zero]
    exact w357961.v556251.w033000 w189081
  · apply w215440.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : ((2 * R : ℕ) : ℝ) < β
    · rw [w619423 β hβ]; exact bot_le
    · push_neg at hβ
      exact (w628890 β _).trans (w357961.v556251.w884251 (by linarith) w189081)
  · intro b hb1 hb2
    rw [v746865.w922226]
    have w899486 := w630002 ((z.v933416 R).step b)
    apply w215440.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : ((2 * R : ℕ) : ℝ) < β
    · rw [w619423 β hβ]; exact bot_le
    · push_neg at hβ
      by_cases w480332 : β ≤ (b : ℝ) - 1
      · exact ((w628890 β _).trans (w357961.v556251.w884251 (by linarith) w189081)).trans le_sup_left
      · push_neg at w480332
        refine le_sup_of_le_right ?_
        have w424931 : (z.v933416 R).step β ≤ (z.v933416 R).step b := by
          simp only [w560912.w328518]
          rw [hzi (β - R)]
          apply z.anti
          have : ((b : ℤ) - R) ≤ ⌈β - R⌉ := by
            rw [Int.le_ceil_iff]; push_cast; linarith
          exact_mod_cast this
        calc (A.pl P).T.w857491 (-β) ((A.pl P).w199037 ((z.v933416 R).step β))
            ≤ (A.pl P).T.w857491 (-β) ((A.pl P).w199037 ((z.v933416 R).step b)) :=
              (w357961.v556251.w369498 _ (w630002 _) w899486).2 ((A.pl P).w199037.monotone w424931)
          _ ≤ (A.pl P).T.w857491 (-((2 * R : ℕ) : ℝ)) ((A.pl P).w199037 ((z.v933416 R).step b)) :=
              w357961.v556251.w884251 (by linarith) w899486

theorem w639941 (N : ℕ) (f : ℕ → ℝ) :
    ∑ b ∈ Finset.Icc 1 N, f b = ∑ i ∈ Finset.range N, f (N - i) := by
  apply Finset.sum_nbij' (fun b => N - b) (fun i => N - i)
  · intro b hb; simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro i hi; simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro b hb; simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro i hi; simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro b hb; simp only [Finset.mem_Icc] at hb; congr 1; omega

theorem w573392 (hW : w719885 A) (P : Nat.Primes) (S : A.M.Sub Unit) {z : A.M.F}
    (hz : (Set.range z.step).Finite) (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    A.w689796 P S ((A.pl P).v885041 z) ≤ w530770 (w560912.v777704 (A.red P S)) (A.w420401 P z).w219048 := by
  obtain ⟨w669257, w221876⟩ := w560912.w508773 hz
  set R : ℕ := ⌈(w669257 : ℝ)⌉₊ with w726349
  have w181890 : (w669257 : ℝ) ≤ R := Nat.le_ceil _
  have hR : w560912.v804745 z R := ⟨fun a ha => w221876.low a (by linarith), fun a ha => w221876.high a (by linarith)⟩
  obtain ⟨h1, h2, h3⟩ := w234717 P hz hzi hR
  have hpure := A.w087250 P S
  have w359813 := v556251.w070595 hpure.1 ((A.pl P).w893878 (z.v933416 R)).pt.2 h1 h2
    (U := fun b => A.w199037 P ((z.v933416 R).step b)) (fun b => (A.w087250 P _).1) h3
  simp only [hW P S] at w359813
  have hnz := ((A.pl P).w893878 z).pt.2
  have e2 : ((A.pl P).v885041 z).pt.1 = (A.pl P).T.w857491 (-(-z.v463997)) ((A.pl P).w893878 z).pt.1 := by
    rw [neg_neg]; exact (A.pl P).w261241 z
  have w583709 := w357961.v556251.w933950 hpure.1 hnz (-z.v463997)
  have w462446 := w357961.v556251.w933950 hpure.1 hnz (R : ℝ)
  rw [(A.pl P).w495249 z R, w462446] at w359813
  have w877478 : A.red P (⊥ : A.M.Sub Unit) = ⊥ :=
    (w322504.w481802 bot_le (by rw [A.w884336, w322504.w629957, w322504.w629957])).symm
  have hIS : w904492.w656444.w833015 (A.w420401 P z) := by
    intro a; rw [v746865.w345391, v746865.w345391, hzi a]
  have w184270 : w560912.v804745 (A.w420401 P z) R :=
    ⟨fun a ha => by rw [v746865.w345391, hR.low a ha, A.w058615 P],
     fun a ha => by rw [v746865.w345391, hR.high a ha, w877478]⟩
  have hip := w904492.w656444.w833015.w649972 hIS w184270 (A.red P S)
  have hsum : ∑ b ∈ Finset.Icc 1 (2 * R), w322504.w553964 (M := (A.res P).M)
      (A.red P S ⊓ A.red P ((z.v933416 R).step b)) =
      ∑ i ∈ Finset.range (2 * R), val (A.red P S ⊓ (A.w420401 P z).step (R - i)) := by
    rw [w639941]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ 2 * R := by simp only [Finset.mem_range] at hi; omega
    have hc : ((2 * R - i : ℕ) : ℝ) - R = R - i := by rw [Nat.cast_sub hi']; push_cast; ring
    rw [w322504.w230914, v746865.w345391, w560912.w328518, hc]
  have w850081 : w530770 (w560912.v777704 (A.red P S)) (A.w420401 P z).w219048 =
      w530770 (w560912.v777704 (A.red P S)) (A.w420401 P z) + (-(A.w420401 P z).v463997) * (w560912.v777704 (A.red P S)).v463997 :=
    w560912.w744319 _ _ _
  have w107972 : val (A.red P S) = w322504.w553964 S := by rw [w322504.w230914, A.w884336]
  rw [w560912.w489059, w107972, v746865.w194888] at w850081
  have w690065 : A.w689796 P S ((A.pl P).v885041 z) =
      (A.pl P).T.w605439 (A.w199037 P S) ((A.pl P).w893878 z).pt.1 + -z.v463997 * (A.pl P).T.v857391 (A.w199037 P S) := by
    rw [← w583709, ← e2]; rfl
  rw [w690065, w850081, hpure.2]
  rw [hpure.2] at w359813
  rw [w107972] at hip
  linarith

theorem w629262 (hW : w719885 A) (P : Nat.Primes) {y z : A.M.F} (hy : (Set.range y.step).Finite)
    (hz : (Set.range z.step).Finite) (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    (A.pl P).b y ((A.pl P).v885041 z) ≤ w530770 (A.w420401 P y) (A.w420401 P z).w219048 := by
  have w143865 : (A.pl P).w907786 ((A.pl P).v885041 z) = 0 := ((A.pl P).w453492 z z).2.1
  rw [v746865.w378804 P hy w143865]
  obtain ⟨w669257, w221876⟩ := w560912.w508773 hy
  have hR : (0 : ℝ) ≤ w669257 := w669257.2
  have w800715 : (A.w420401 P y).step (-(w669257 : ℝ)) = ⊤ := by
    rw [v746865.w345391, w221876.low _ le_rfl, A.w058615 P]
  have w877478 : A.red P (⊥ : A.M.Sub Unit) = ⊥ :=
    (w322504.w481802 bot_le (by rw [A.w884336, w322504.w629957, w322504.w629957])).symm
  have w539582 : ∀ a > (w669257 : ℝ), (A.w420401 P y).step a = ⊥ := fun a ha => by
    rw [v746865.w345391, w221876.high a ha, w877478]
  have w670618 : v296260 ((A.res P).M.Sub Unit) = 1 := by rw [w322504.w948958]; exact (A.res P).mass
  rw [w560912.w727992 hR w800715 w539582, w560912.w432460 w670618, mul_zero, zero_add]
  have w579418 : ∀ a ∉ Set.Ioc (-(w669257 : ℝ)) w669257, A.w689796 P (y.step a) ((A.pl P).v885041 z) = 0 := by
    intro a ha
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ha
    rcases ha with ha | ha
    · rw [w221876.low a ha]; exact v746865.w349116 P w143865
    · rw [w221876.high a ha]; exact v746865.w740316 P _
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero w579418,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hfi : MeasureTheory.Integrable fun a => A.w689796 P (y.step a) ((A.pl P).v885041 z) :=
    w560912.w517048 hy (fun S => A.w689796 P S ((A.pl P).v885041 z)) (v746865.w740316 P _) (v746865.w349116 P w143865)
  refine intervalIntegral.integral_mono_on (by linarith) hfi.intervalIntegrable
    (w560912.w864124 (A.w420401 P y) _ _ _) (fun a _ => ?_)
  rw [v746865.w345391]
  exact w573392 hW P _ hz hzi

theorem w622576 {A : v746865} (h : w719885 A) : w062931 A := by
  intro P y z hz hzi
  have w143865 : (A.pl P).w907786 ((A.pl P).v885041 z) = 0 := ((A.pl P).w453492 z z).2.1
  have w670618 : v296260 ((A.res P).M.Sub Unit) = 1 := by rw [w322504.w948958]; exact (A.res P).mass
  have w934791 : v296260 (A.M.Sub Unit) = 1 := w080701.w280452 A
  have hf : Continuous fun y : A.M.F => (A.pl P).b y ((A.pl P).v885041 z) := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (dist ((A.pl P).v885041 z) v887503.o))
      fun y y' => ?_).continuous
    have h4 := ((A.pl P).w453492 y y').2.2.2.2 _ v887503.o w143865 (A.pl P).w464316
    rw [(A.pl P).w206923, (A.pl P).w206923, sub_zero, sub_zero] at h4
    rw [Real.dist_eq, Real.coe_toNNReal _ dist_nonneg, mul_comm]
    exact h4.trans (mul_le_mul_of_nonneg_right (w560912.w473092 w934791 y y') dist_nonneg)
  have hg : Continuous fun y : A.M.F => w530770 (A.w420401 P y).w219048 (A.w420401 P z).w219048 := by
    have hc : Continuous fun y : A.M.F => (A.w420401 P y).w219048 :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun y y' => by
        rw [NNReal.coe_one, one_mul]
        exact (w560912.w473092 w670618 _ _).trans (w080701.w586893 P y y')).continuous
    unfold w903466.w530770 w903466.w225675
    fun_prop
  have w005232 : IsClosed {y : A.M.F | (A.pl P).b y ((A.pl P).v885041 z) ≤ w530770 (A.w420401 P y).w219048 (A.w420401 P z).w219048} :=
    isClosed_le hf hg
  have hsub : {y : A.M.F | (Set.range y.step).Finite} ⊆
      {y : A.M.F | (A.pl P).b y ((A.pl P).v885041 z) ≤ w530770 (A.w420401 P y).w219048 (A.w420401 P z).w219048} := by
    intro y hy
    have e : w530770 (A.w420401 P y).w219048 (A.w420401 P z).w219048 = w530770 (A.w420401 P y) (A.w420401 P z).w219048 := by
      rw [w560912.w401340 w670618]
      have := w560912.w744319 (A.w420401 P y) (A.w420401 P z) (-(A.w420401 P z).v463997)
      change _ = w530770 (A.w420401 P y) ((A.w420401 P z).v933416 (-(A.w420401 P z).v463997))
      rw [this]; ring
    simp only [Set.mem_setOf_eq, e]
    exact w629262 h P hy hz hzi
  have hd : closure {y : A.M.F | (Set.range y.step).Finite} = Set.univ := w560912.w524577.closure_eq
  exact w005232.closure_subset_iff.2 hsub (hd ▸ Set.mem_univ y)

end Arith

end w883580
