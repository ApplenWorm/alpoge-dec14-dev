module
public import P.M67439
public import P.M08314
public import P.M00621

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field.w083008
open w357961 w357961.w080701

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : w865716 b c)

theorem w432124 {j : ℕ} (hj : j < G.N) : w369767 (top G j) := by
  classical
  let w403562 : Fin G.N := ⟨j, hj⟩
  have h1 := (w250976 (E := fun ω (k : Fin G.n) => G.X k ω)
    (E' := fun ω => (G.Z ω, G.R ω, fun i : Fin G.N => (G.w007812 i ω, G.w065886 i ω)))).mp G.w405995
  have h2 := (w250976 (E := G.Z)
    (E' := fun ω => (G.R ω, fun i : Fin G.N => (G.w007812 i ω, G.w065886 i ω)))).mp h1.2.1
  have h3 := (w250976 (E := G.R) (E' := fun ω (i : Fin G.N) => (G.w007812 i ω, G.w065886 i ω))).mp h2.2.1
  have hW : w369767 fun ω => (G.w007812 j ω, G.w065886 j ω) :=
    ((w834876 (E := fun (i : Fin G.N) ω => (G.w007812 i ω, G.w065886 i ω))).mp h3.2.1).1 w403562
  have w300802 : Indep (fun ω (k : Fin G.n) => G.X k ω) (fun ω => (G.w007812 j ω, G.w065886 j ω)) :=
    h1.2.2.mono (w063112.w656511 _) (fun ω ω' h => congrArg (fun p => p.2.2 w403562) h)
  have hP : w369767 fun ω => ((fun k : Fin G.n => G.X k ω), (G.w007812 j ω, G.w065886 j ω)) :=
    w250976.mpr ⟨h1.1, hW, w300802⟩
  have hQ : w369767 fun ω => (((fun k : Fin G.n => G.X k ω), G.w065886 j ω), G.w007812 j ω) :=
    w063112.w523873 hP
      ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
  obtain ⟨w711901, -, w418712⟩ := w250976.mp hQ
  have hXZ : w369767 fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω) :=
    w250976.mpr ⟨h1.1, h2.1, h1.2.2.mono (w063112.w656511 _) (fun ω ω' h => congrArg Prod.fst h)⟩
  obtain ⟨g, hg⟩ := conj' hXZ.1 w711901.1 (w063112.w664926 hXZ w711901)
  have w711106 : ∀ ω, ∀ k < G.n, G.X k (g.1.symm ω) = G.X k ω := fun ω k hk =>
    congrFun (congrArg Prod.fst (congrFun hg ω)) ⟨k, hk⟩
  have w455624 : ∀ ω, G.Z (g.1.symm ω) = G.w065886 j ω := fun ω => congrArg Prod.snd (congrFun hg ω)
  have w605702 : ∀ ω, lam G (g.1.symm ω) = lam G ω := fun ω =>
    Finset.sum_congr rfl fun k hk => by rw [w711106 ω k (Finset.mem_range.mp hk)]
  have hB := G.w792467 (Nat.zero_le _)
  have hB' : (fun ω => w909024 b (G.M 0) (G.w641148 0 ω)) =
      fun ω => w909024 b (G.M 0) (lam G ω + (G.S : 𝓞 L) * w136914 b (G.Z ω)) :=
    funext fun ω => by rw [w400691 G ω, w147857]
  rw [hB'] at hB
  have hT : w369767 fun ω => w909024 b (G.M 0) (lam G ω + (G.S : 𝓞 L) * w136914 b (G.w065886 j ω)) := by
    have h := hB.w205776 g
    have he : w205776 g (fun ω => w909024 b (G.M 0) (lam G ω + (G.S : 𝓞 L) * w136914 b (G.Z ω))) =
        fun ω => w909024 b (G.M 0) (lam G ω + (G.S : 𝓞 L) * w136914 b (G.w065886 j ω)) := by
      funext ω
      show w909024 b (G.M 0) (lam G (g.1.symm ω) + (G.S : 𝓞 L) * w136914 b (G.Z (g.1.symm ω))) = _
      rw [w605702, w455624]
    rwa [he] at h
  have w806241 : Indep (fun ω => w909024 b (G.M 0) (lam G ω + (G.S : 𝓞 L) * w136914 b (G.w065886 j ω))) (G.w007812 j) :=
    w418712.mono (fun ω ω' h => by
      have hx : ∀ k < G.n, G.X k ω = G.X k ω' := fun k hk => congrFun (congrArg Prod.fst h) ⟨k, hk⟩
      have hz : G.w065886 j ω = G.w065886 j ω' := congrArg Prod.snd h
      have hl : lam G ω = lam G ω' :=
        Finset.sum_congr rfl fun k hk => by rw [hx k (Finset.mem_range.mp hk)]
      show w909024 b _ (lam G ω + _ * w136914 b (G.w065886 j ω)) = w909024 b _ (lam G ω' + _ * w136914 b (G.w065886 j ω'))
      rw [hl, hz]) (w063112.w656511 _)
  have hS := (Indep.w381272 hT w806241 fun r => Equiv.addRight (w909024 b (G.M 0) (G.v641011 * w136914 b r))).1
  have htop : top G j = fun ω => Equiv.addRight (w909024 b (G.M 0) (G.v641011 * w136914 b (G.w007812 j ω)))
      (w909024 b (G.M 0) (lam G ω + (G.S : 𝓞 L) * w136914 b (G.w065886 j ω))) := by
    funext ω
    simp only [top, Equiv.coe_addRight, w575385]
    abel
  rw [htop]
  exact hS

end w883580.Field.w083008
