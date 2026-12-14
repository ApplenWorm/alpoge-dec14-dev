import P.M83392
import P.M12042

namespace w439130.w276051.w306826
open w439130.w611278 w439130.w611278.w960669 w439130.w611278.w808686 w439130.V.w618655 w439130.V.w214750 w595962 Finset NumberField Height Module

def w209286 : ℕ → ℕ → ℕ → ℕ :=
  w653052 E.w858269 w364882.w832872 (w126701 (w126701 w364882.w832872)) w364882.w832872

structure w652623 (B : ℕ → ℕ) : Prop where
  good : w767388 B
  w290733 : w855058 B w104254
  w788304 : ∀ b, w364882.w832872 b ≤ B b
  sections : ∀ i j k, w209286 i j k ≤ B (i + j + k)
  frames : ∀ g n M, w860485 g M (n + 1) ≤ B (g + n + M)
  relations : ∀ i j k, v281166.w575119 w355307 i ≤ B (i + j + k)

theorem w310975 {G : ℕ → ℕ} (h : w767388 G) : Lift G (w126701 G) :=
  ⟨h, fun b => by simpa using h.w111181 (i := 1) (by norm_num) b⟩

theorem w505422 {B : ℕ → ℕ} (hB : w652623 B) {M₃ : ℕ → ℕ → ℕ} (hA : v429426 M₃) : w855058 (w126701^[3] B)
    (w771794 w663125 (fun g n => 4 * w054315 g (n + 1)) M₃) := by
  intro G hG
  have h₀ := hB.good
  have up : ∀ i ≤ 3, ∀ b, w126701^[i] B b ≤ G b := fun i hi b => by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
    exact (h₀.w375972 i j b).trans (hj ▸ hG b)
  have w344057 : w855058 B w247482 := fun G' h =>
    w791733.w564485.2.2.2.2 G' fun b => (hB.w788304 b).trans (h b)
  have J : v383889 1 B G := ⟨h₀, up 1 (by norm_num)⟩
  have L : Lift B G := ((w174552 _ h₀).2.2.2.2.2.2.2.2.2.2 0 _ J).1
  have t₀ := w344057 _ fun _ => le_rfl
  have w055576 := w344057 G (up 0 (by norm_num))
  have l := (w791733.w564485.2.2.2.2 _ fun _ => le_rfl).2.1
  refine ⟨⟨w055576.1, w055576.2.1, w055576.2.2, w364882.w362385 _ _ J t₀.1.1.1 t₀.1.1.2.2.2.1,
    w364882.w567622 _ _ L t₀.1.1.2.1 t₀.1.1.2.2.2.1, w364882.w731408 _ _ L⟩, w708419 _ _ J t₀, ?_,
    hB.w290733 G (up 0 (by norm_num)), ?_, ?_, hA.1, (hA.2 _ _ J).1, (hA.2 _ _ J).2⟩
  · intro 𝒞 g e b N p₀ hs hg w469849 he hb w114966 d n hp K K' _ _ _ _ _ hd t y hI hΔ ht
    refine (w441968 w041746 l.2.2.2.2.1 l.2.2.1
      (w791733.w151989 w791733.w564485.2.1 _ fun _ => le_rfl)
        𝒞 g e b N p₀ hs hg w469849 he hb w114966 d n hp K K' hd t y hI hΔ ht).trans ?_
    beta_reduce
    gcongr
    exact (hB.sections N d n).trans (up 0 (by norm_num) _)
  · intro g hg
    have hL := w360186 g hg
    have hR := v281166.w087200 w733422 g
    refine ⟨Nat.mul_pos hL.1 hR.1, fun M hM hd => ?_⟩
    have w378092 := hL.2 M hM ((Dvd.intro _ rfl).trans hd)
    refine ⟨w378092, fun s₀ => ?_⟩
    have h₁ := h₀.w126701
    have h₂ := h₁.w126701
    have L₀ := w310975 h₀
    have L₁ := w310975 h₁
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hG
    have t₁ := w344057 _ h₀.w464388
    have le : ∀ b, B b ≤ w126701 (w126701 B) b := fun b => (h₀.w464388 b).trans (h₁.w464388 b)
    generalize w126701 (w126701 B) = H at h₂ L₁ le hG
    have lt := h₂.v269580 (g + M + s₀)
    have hrel : w031002 g M (H (g + M + s₀)) := w524064 ((hB.relations (g + M) s₀ 0).trans (le _))
      (hR.2 M hM ((Dvd.intro_left _ rfl).trans hd))
    have lt₁ := h₂.v269580 (H (g + M + s₀))
    have lt₂ := h₂.v269580 (H (H (g + M + s₀)))
    have w446795 := h₂.v269580 (H (H (H (g + M + s₀))))
    obtain ⟨P, hP⟩ := w525279 w860766 _ _ L₁ t₁ g M _ w378092 (by omega)
      (w403386 _ _ L₁ g M _ w378092 (by omega) hrel)
    refine ⟨_, by omega, ?_, w887866 _ _ L₁ t₁ (w258928 _ _ L₀ t₀) g M _ P w378092 hP⟩
    refine le_trans (h₂.w324033 (i := 4) (j := 99 ^ 1) (by norm_num) le_rfl)
      ((h₂.w111181 (by norm_num) _).trans (hG _))
  · intro g hg n
    refine ⟨(w552003 g hg n).1, fun M hM hd τ hτ K K' _ _ _ _ _ i y w hy hw => ?_⟩
    refine ((w552003 g hg n).2 M hM hd τ hτ K K' i y w hy hw).trans ?_
    beta_reduce
    gcongr
    exact (hB.frames g n M).trans (up 0 (by norm_num) _)

def w247265 (M₃ : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ := w844262 w663125 (fun g n => 4 * w054315 g (n + 1)) M₃

theorem w050965 {B : ℕ → ℕ} (hB : w652623 B) (S : w836271) {M₃ : ℕ → ℕ → ℕ} (hA : v429426 M₃) :
    w071044 (w247265 M₃) fun g n M d => w126701^[6] (w126701^[3] B) (g + n + M + d) :=
  w079513 S (hB.good.w812168 3) (w505422 hB hA)

end w439130.w276051.w306826
