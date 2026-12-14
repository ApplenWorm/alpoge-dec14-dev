module
public import P.M80466

@[expose] public section

namespace w439130.w611278.v160468

@[ext]
private structure w395384 (p : ℕ) {K : Type} [CommRing K] (ε : K) where
  fst : K
  snd : K

namespace w395384

variable {p : ℕ} {K : Type} [CommRing K] {ε : K}

private instance : Zero (w395384 p ε) := ⟨⟨0, 0⟩⟩

private instance : One (w395384 p ε) := ⟨⟨1, 0⟩⟩

private instance : Add (w395384 p ε) :=
  ⟨fun v w => ⟨v.fst + w.fst, v.snd + w.snd - ε * v978183 p v.fst w.fst⟩⟩

private instance : Neg (w395384 p ε) :=
  ⟨fun v => ⟨-v.fst, -v.snd + ε * v978183 p v.fst (-v.fst)⟩⟩

private instance : Mul (w395384 p ε) :=
  ⟨fun v w => ⟨v.fst * w.fst, v.fst ^ p * w.snd + w.fst ^ p * v.snd⟩⟩

private theorem v974325 : (0 : w395384 p ε) = ⟨0, 0⟩ := rfl

private theorem v509656 : (1 : w395384 p ε) = ⟨1, 0⟩ := rfl

private theorem v924459 (v w : w395384 p ε) :
    v + w = ⟨v.fst + w.fst, v.snd + w.snd - ε * v978183 p v.fst w.fst⟩ := rfl

private theorem v088909 (v : w395384 p ε) :
    -v = ⟨-v.fst, -v.snd + ε * v978183 p v.fst (-v.fst)⟩ := rfl

private theorem v329996 (v w : w395384 p ε) :
    v * w = ⟨v.fst * w.fst, v.fst ^ p * w.snd + w.fst ^ p * v.snd⟩ := rfl

private abbrev v799659 [hp : Fact p.Prime] [CharP K p] (h : w108579) :
    CommRing (w395384 p ε) :=
  CommRing.ofMinimalAxioms
    (fun u v w => by
      ext
      · simp only [v924459]; ring
      · simp only [v924459]
        linear_combination (-ε) * (h p hp.out K u.fst v.fst w.fst).2.1)
    (fun v => by ext <;> simp [v974325, v924459, w087154])
    (fun v => by
      ext
      · simp [v088909, v924459, v974325]
      · simp only [v088909, v924459, v974325]
        rw [(h p hp.out K (-v.fst) v.fst 0).1]; ring)
    (fun u v w => by ext <;> simp only [v329996] <;> ring)
    (fun v w => by ext <;> simp only [v329996] <;> ring)
    (fun v => by ext <;> simp [v509656, v329996])
    (fun u v w => by
      ext
      · simp only [v924459, v329996]; ring
      · simp only [v924459, v329996]
        rw [add_pow_char, (h p hp.out K v.fst w.fst u.fst).2.2]; ring)

end w395384

theorem w573042 : w049880 := by
  intro h p _ K _ _ ε
  let := w395384.v799659 (ε := ε) h
  refine ⟨w395384 p ε, inferInstance,
    { toFun := w395384.fst, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }, w395384.snd, ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
    fun v w hvw => w395384.ext (congrArg Prod.fst hvw) (congrArg Prod.snd hvw),
    fun x => ⟨⟨x.1, x.2⟩, rfl⟩⟩

end w439130.w611278.v160468
