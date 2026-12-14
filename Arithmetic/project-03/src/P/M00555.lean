module
public import P.M89147
public import P.M24525
public import P.M54223

@[expose] public section

noncomputable section

open NumberField Polynomial
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

theorem w414787 {F : Type} [Field F] [NumberField F] {J : ℝ} {G : ℕ → ℕ} (hG : w767388 G) {b n r : ℕ}
    (hn : n ≤ b) (hr : r ≤ b) {E : F[X][Y]} (hE : (w438057 F J).w284285.size E ≤ b) :
    (w438057 F J).v185148.size (w850227 r (w038230 r (w650994 n E))) ≤ w126701^[2] G b ∧
      ∀ a, (w438057 F J).size (w128588 r (w038230 r (w650994 n E)) a) ≤ w126701^[2] G b := by
  have hd : (w438057 F J).v185148.size (w650994 n E) ≤ G^[9] b :=
    (w438057 F J).w395765 hG (hG.v558824 0 hn) hE
  have hm : (w438057 F J).v185148.size (w038230 r (w650994 n E)) ≤ G^[9 + 8] b :=
    w633855 hG (hG.v558824 9 hr) hd
  have hH : w767388 (w126701^[1] G) := hG.w812168 1
  have hm' : (w438057 F J).v185148.size (w038230 r (w650994 n E)) ≤ (w126701^[1] G)^[1] b :=
    hG.w033403 (by norm_num) hm
  have hr' : r ≤ (w126701^[1] G)^[1] b := hH.v558824 1 hr
  obtain ⟨h₁, h₂⟩ := v100803.w728736 (w438057 F J) hG w117088 hr' hm'
  have w974735 : ∀ {x : ℕ}, x ≤ w126701 G ((w126701^[1] G)^[1] b) → x ≤ w126701^[2] G b := fun hx =>
    hG.w219179 (k := 1) (n := 2) (by norm_num) (hG.w970934 (k := 1) (l := 1) (i := 1) le_rfl hx)
  exact ⟨w974735 h₁, fun a => w974735 (h₂ a)⟩

end w439130.w250134
