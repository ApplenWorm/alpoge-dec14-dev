module
public import P.M67439

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field.w083008
open w357961 w357961.w080701

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : w865716 b c)

theorem w083346 {j : ℕ} (hj : j < G.N) : ∃ g : w328301,
    (∀ k < G.n, w205776 g (G.X k) = fun ω => w251105 b (G.X k ω) (G.v911147 k * w136914 b (G.w007812 j ω))) ∧ w205776 g G.Z = G.w065886 j := by
  classical
  let w060009 : w131897 → ((k : Fin G.n) → w778835 D (G.w990750 k)) := fun ω k => G.X k ω
  let W : w131897 → w778835 D G.w005243 × w778835 D G.B₀ := fun ω => (G.w007812 j ω, G.w065886 j ω)
  obtain ⟨w178899, w040816, hI⟩ := w250976.mp G.w405995
  obtain ⟨w512847, w198014, -⟩ := w250976.mp w040816
  obtain ⟨-, hCs, -⟩ := w250976.mp w198014
  have hW : w369767 W :=
    ((w834876 (E := fun i : Fin G.N => fun ω => (G.w007812 i ω, G.w065886 i ω))).mp hCs).1 ⟨j, hj⟩
  have hXZ : Indep w060009 G.Z :=
    hI.mono (w063112.w656511 _) fun ω ω' h => congrArg Prod.fst h
  have w300802 : Indep w060009 W :=
    hI.mono (w063112.w656511 _) fun ω ω' h => congrArg (fun p => p.2.2 ⟨j, hj⟩) h
  have hV : w369767 fun ω => (w060009 ω, G.Z ω) := w250976.mpr ⟨w178899, w512847, hXZ⟩
  obtain ⟨hS, hSI⟩ := Indep.w381272 w178899 w300802 fun w : w778835 D G.w005243 × w778835 D G.B₀ =>
    Equiv.addRight (fun k : Fin G.n => w909024 b (G.w990750 k) (G.v911147 k * w136914 b w.1))
  have hZc : w369767 (G.w065886 j) := w063112.w949131 hW
  have w329909 := hSI.mono (w063112.w656511 _)
    (show w704569 (G.w065886 j) W from fun ω ω' h => congrArg Prod.snd h)
  have hV' := w250976.mpr ⟨hS, hZc, w329909⟩
  obtain ⟨g, hg⟩ := conj' hV.1 hV'.1 (w063112.w664926 hV hV')
  refine ⟨g, fun k hk => ?_, ?_⟩
  · funext ω
    exact congrFun (congrArg Prod.fst (congrFun hg ω)) ⟨k, hk⟩
  · funext ω
    exact congrArg Prod.snd (congrFun hg ω)

end w883580.Field.w083008
