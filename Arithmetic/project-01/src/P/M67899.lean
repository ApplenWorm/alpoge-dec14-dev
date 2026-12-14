module
public import P.M34591
public import P.M60249
public import P.M25804
public import P.M91665

@[expose] public section

noncomputable section
namespace w439130.w611278.v274497
open w439130.w611278.w681870 w439130.w611278.Dual w439130.w611278.w561494 w112133

public theorem w993257 : w997902 → w603376 → w189488 → w945703 → v306242 := by
  intro k w188932 hV hX K _ A m hm hg
  obtain ⟨F, _, _, ψ, hψ, hcov, hreg, hsum⟩ := w370779 k K A m hm hg
  have hbase : ∀ {Ω Ω' : Type} [Field Ω] [Algebra w687479 Ω] [Field Ω'] [Algebra w687479 Ω'] (l : Ω →ₐ[w687479] Ω'),
      (l : Ω →+* Ω').comp ((algebraMap w687479 Ω).comp (algebraMap K w687479)) =
        (algebraMap w687479 Ω').comp (algebraMap K w687479) := fun l => by
    rw [← RingHom.comp_assoc, l.comp_algebraMap]
  refine ⟨F, _, _, ψ, hψ, hcov, fun {_} => ⟨fun P χ hP => ?_, fun P R χ χ' B hP hR hB hind => ?_⟩⟩
  · obtain ⟨b, hb, hbv⟩ := hX K A.v777681 F (algebraMap K w687479) ψ hψ χ
      ((k.w158682 K ℂ A (v929462 K)).2.1 P χ hP).1
    obtain ⟨-, ι, P₁, h₁, h₂⟩ := hsum
    have e : A.w565484 (b : F →+* ℂ) (hbase b) P₁ = P := by
      have := ((k.w158682 K F A _).2.2.2 ℂ _ _ (hbase b)).2 _ _ h₁
      rw [hb] at this
      exact ((k.w158682 K ℂ A (v929462 K)).1 χ ((k.w158682 K ℂ A (v929462 K)).2.1 P χ hP).1).unique this hP
    have := ((k.w158682 K F A _).2.2.2 ℂ _ _ (hbase b)).2 _ _ h₂
    rw [map_neg, e] at this
    exact ⟨_, this, fun y => hbv _⟩
  have hχ := ((k.w158682 K ℂ A (v929462 K)).2.1 P χ hP).1
  have hχ' := ((k.w158682 K ℂ A (v929462 K)).2.1 R χ' hR).1
  obtain ⟨b, hb, hbv⟩ := hX K A.v777681 F (algebraMap K w687479) ψ hψ χ hχ
  obtain ⟨b', hb', w747427⟩ := hX K A.v777681 F (algebraMap K w687479) ψ hψ χ' hχ'
  have hdis : v873174 b b' := by
    refine w058976 k.w539467 hreg.1 b b' ?_
    have := w093316 (b' : F →+* ℂ) B
      (fun e => IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨y, rfl⟩; exact hB y) (w747427 e)) hind
    rw [← hb] at this
    exact this
  obtain ⟨Φ, _, _, i₁, i₂, μ, P₀, Q₀, w728137, h₁, h₂, h₃, w365541⟩ := v908891 k hψ hreg hsum
  obtain ⟨l, hl₁, hl₂⟩ := ((k.w802620 F F).2 ℂ b b').2.2 Φ i₁ i₂ w728137 hdis
  have htop := (((k.w802620 F F).2 Φ i₁ i₂).2.1.1 w728137).2
  have c₁ : (l : Φ →+* ℂ).comp ((i₁ : F →+* Φ).comp ψ) = χ := by
    rw [← hb]; ext y; exact congrArg (fun f : F →ₐ[w687479] ℂ => f (ψ y)) hl₁
  have c₂ : (l : Φ →+* ℂ).comp ((i₂ : F →+* Φ).comp ψ) = χ' := by
    rw [← hb']; ext y; exact congrArg (fun f : F →ₐ[w687479] ℂ => f (ψ y)) hl₂
  have push := ((k.w158682 K Φ A _).2.2.2 ℂ (l : Φ →+* ℂ) _ (hbase l)).2
  have e₁ : A.w565484 (l : Φ →+* ℂ) (hbase l) P₀ = P := by
    have := push _ _ h₁
    rw [c₁] at this
    exact ((k.w158682 K ℂ A (v929462 K)).1 χ hχ).unique this hP
  have e₂ : A.w565484 (l : Φ →+* ℂ) (hbase l) Q₀ = R := by
    have := push _ _ h₂
    rw [c₂] at this
    exact ((k.w158682 K ℂ A (v929462 K)).1 χ' hχ').unique this hR
  have w167635 := push _ _ h₃
  rw [map_add, e₁, e₂] at w167635
  have hsub : IntermediateField.adjoin w687479 (Set.range (l.comp i₁) ∪ Set.range (l.comp i₂)) ≤
      IntermediateField.adjoin w687479 (Set.range χ ∪ Set.range χ') := by
    rw [hl₁, hl₂, IntermediateField.adjoin_le_iff]
    rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact IntermediateField.adjoin_le_iff.2 (Set.subset_union_left.trans (IntermediateField.subset_adjoin _ _)) (hbv z)
    · exact IntermediateField.adjoin_le_iff.2 (Set.subset_union_right.trans (IntermediateField.subset_adjoin _ _)) (w747427 z)
  refine ⟨_, w167635, fun y => hsub (w652438 i₁ i₂ l htop _), fun D hD => ?_⟩
  have w105903 : AlgebraicIndependent w687479 (χ' ∘ fun j => (m.coord j : A.v777681)) := by
    rw [← hb']
    exact hreg.1.1.map' (f := b') b'.toRingHom.injective
  choose E _ hE using fun i : Fin A.dim => (w188932 (Fin A.dim) _).1 ⊥ (fun j => if i = j then 1 else 0)
    (w520807 w105903)
  have hz : ∀ i j, D i ((l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ (m.coord j)))) = 0 := fun i j => by
    rw [show (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ (m.coord j))) = χ' (m.coord j) from RingHom.congr_fun c₂ _]
    exact hD i _
  have hz' : ∀ i j, E i ((l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ (m.coord j)))) = if i = j then 1 else 0 := fun i j => by
    rw [show (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ (m.coord j))) = χ' (m.coord j) from RingHom.congr_fun c₂ _]
    exact hE i j
  have w225853 : ∀ i c, Fin.append D E i ((l : Φ →+* ℂ) (algebraMap w687479 Φ c)) = 0 := fun i c => by
    rw [show (l : Φ →+* ℂ) (algebraMap w687479 Φ c) = algebraMap w687479 ℂ c from l.commutes c]
    exact Derivation.map_algebraMap _ _
  have w403742 : ∀ (φ₁ φ' : Φ) (x₁ x' : Fin (A.dim + A.dim) → Φ), v489398 w687479 φ₁ x₁ = v489398 w687479 φ' x' →
      v080867 φ₁ x₁ (l : Φ →+* ℂ) (Fin.append D E) = v080867 φ' x' (l : Φ →+* ℂ) (Fin.append D E) :=
    fun φ₁ φ' x₁ x' => ((hV w687479 Φ (A.dim + A.dim) φ₁ x₁ (l : Φ →+* ℂ) (Fin.append D E) 1 0).1 w225853).1 φ' x'
  have w713276 : (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ m.coeff)) ≠ 0 := (map_ne_zero _).2 ((map_ne_zero _).2 hreg.2.1)
  have e₁ : v080867 (μ (ψ m.coeff) * i₂ (ψ m.coeff))
      (Fin.append (μ ∘ fun j => ψ (m.coord j)) (i₂ ∘ fun j => ψ (m.coord j))) (l : Φ →+* ℂ) (Fin.append D E) =
      (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ m.coeff)) *
        v080867 (m.coeff : A.v777681) (fun j => m.coord j) ((l : Φ →+* ℂ).comp ((μ : F →+* Φ).comp ψ)) D :=
    w378595 _ _ _ _ _ _ _ hz hz'
  have e₂ : ∀ f : Φ, v080867 (f * i₂ (ψ m.coeff))
      (Fin.append (i₁ ∘ fun j => ψ (m.coord j)) (i₂ ∘ fun j => ψ (m.coord j))) (l : Φ →+* ℂ) (Fin.append D E) =
      (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ m.coeff)) * v080867 f (i₁ ∘ fun j => ψ (m.coord j)) (l : Φ →+* ℂ) D :=
    fun f => w378595 _ _ _ _ _ _ _ hz hz'
  have v₁ : v080867 (i₁ (ψ m.coeff)) (i₁ ∘ fun j => ψ (m.coord j)) (l : Φ →+* ℂ) D =
      v080867 (m.coeff : A.v777681) (fun j => m.coord j) χ D := by
    rw [← c₁]; rfl
  rcases w365541 with h | h
  · left
    have := e₁.symm.trans ((w403742 _ _ _ _ h).trans (e₂ _))
    rw [v₁] at this
    exact mul_left_cancel₀ w713276 this
  · right
    have h' : w950081 μ i₂ (ψ m.coeff) (fun j => ψ (m.coord j)) = v489398 w687479
        (-i₁ (ψ m.coeff) * i₂ (ψ m.coeff))
        (Fin.append (i₁ ∘ fun j => ψ (m.coord j)) (i₂ ∘ fun j => ψ (m.coord j))) := by
      rw [h]; simp only [w950081, v489398, neg_mul, neg_smul]
    have := e₁.symm.trans ((w403742 _ _ _ _ h').trans (e₂ _))
    have v₂ : v080867 (-i₁ (ψ m.coeff)) (i₁ ∘ fun j => ψ (m.coord j)) (l : Φ →+* ℂ) D =
        -v080867 (m.coeff : A.v777681) (fun j => m.coord j) χ D := by
      rw [← v₁]; simp only [v080867, map_neg, neg_mul]
    rw [v₂] at this
    exact mul_left_cancel₀ w713276 this

end w439130.w611278.v274497
