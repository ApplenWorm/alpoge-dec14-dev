import P.M54538
import P.M34928
import P.M56867
import P.M75526
import P.M43755
import P.M70747
import P.M35996
import P.M24045
import P.M37779
import P.M62478

namespace w439130.v262029.w374723.w410618
open w439130.E w439130.V.w618655 w439130.V.w214750

theorem w543892 {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop} (hG : w767388 G) {k n : ℕ} (hk : k ≤ n)
    (h : w855058 (w126701^[k] G) P) : w855058 (w126701^[n] G) P := fun G' h' => h G' fun b => by
  have := hG.w375972 k (n - k) b
  rw [Nat.add_sub_cancel' hk] at this
  exact this.trans (h' b)

theorem w358397 (gate : w452307) (w505422 : w994032) (all : w702270)
    (quot : w866467) (field : w589681) (product : w934365) (next : w268237)
    (w381944 : w695829) (zero : w718769) (w382262 : w444116) (w683356 : w394222)
    (w650267 : w924461) (root : w605423) (lang : w069801) (good : w273585)
    (w617252 : w161617) (le : w969798) : w211980 := by
  refine ⟨good, w617252, fun G' hG' => ?_⟩
  obtain ⟨h₀, hc⟩ := w451582 w858269 w949398 w041746 w054233
  have above : ∀ b, w126701^[8] (w347205 w858269 w949398) b ≤ G' b := fun b => (le b).trans (hG' b)
  generalize w347205 w858269 w949398 = G at h₀ hc above
  have w417820 : ∀ {k : ℕ} {P : (ℕ → ℕ) → Prop}, w005269 k P → k ≤ 8 → P G' := fun hP hk =>
    w543892 h₀ hk (hP G h₀ hc) G' above
  exact ⟨w417820 w505422 (by norm_num), w417820 all (by norm_num), w417820 quot le_rfl, w417820 field le_rfl, w417820 gate (by norm_num),
    w417820 product le_rfl, w417820 next le_rfl, w417820 w381944 le_rfl, w417820 zero le_rfl, w417820 w382262 le_rfl, w417820 w683356 le_rfl,
    w417820 w650267 le_rfl, w417820 root le_rfl, w417820 lang le_rfl⟩

theorem w197519 (mono : w061643) : w968718 := by
  intro blocks G G' hL quot w683356 w650267 d
  have hN := w439130.v262029.w451509.w402570.w744943 blocks G G^[99] ⟨hL.1, fun _ => le_rfl⟩ quot w683356
    w650267
  exact mono d _ _ _ _ (fun n => hL.2 (n + d)) (fun n => hL.2 (n + d))
    (w439130.v262029.w451509.w402570.w650426 w439130.v262029.w451509.w402570.w547787 _ d
      (hL.1.iterate (by norm_num)) hN)

theorem w932915 (base : w358024) (w617252 : w919071) (adjoin : w955880)
    (pole : w961356) (w719260 : w244567) (all : w625715) (quot : w401157)
    (field : w037840) (w290733 : w699814) (lang : w324111) (w810432 : w545132)
    (root : w626756) (minpoly : w412501) (transfer : w846283) (kernel : w184491)
    (relative : w341568) (push : w218343) : w313652 := by
  have hconst : w888625 = w126701^[10] w293674 := rfl
  refine ⟨hconst ▸ base.1.w812168 10, w617252, ?_⟩
  rw [hconst]
  have hA : w546638 w293674 := base
  generalize w293674 = A at hA
  intro G hG
  have w720528 : ∀ {k : ℕ} {P : (ℕ → ℕ) → Prop}, w934852 k P → k ≤ 10 → P G := fun hP hk =>
    w543892 hA.1 hk (hP A hA) G hG
  have w533252 : ∀ {P : (ℕ → ℕ) → Prop}, w855058 A P → P G := fun hP =>
    w543892 (k := 0) hA.1 (Nat.zero_le 10) hP G hG
  exact ⟨w533252 hA.2.1, w533252 hA.2.2.1, w720528 adjoin (by norm_num), w533252 hA.2.2.2, w720528 pole (by norm_num),
    w720528 w719260 (by norm_num), w720528 all (by norm_num), w720528 quot le_rfl, w720528 field le_rfl, w720528 w290733 le_rfl,
    w720528 (P := fun G => w805659.w709527 G G) lang le_rfl, w720528 w810432 (by norm_num), w720528 root (by norm_num), w720528 minpoly (by norm_num),
    w720528 transfer (by norm_num), w720528 kernel (by norm_num), w720528 relative (by norm_num), w720528 push (by norm_num)⟩

end w439130.v262029.w374723.w410618
