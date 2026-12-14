import P.M64158

set_option autoImplicit false
namespace v805736.w411425
open v805736.w693728 Set

theorem w133138 (n1 : w810138.F.w966260) : w411425 := by
  intro A X S D 𝓕 w060384 hN hS0 hS hD h
  obtain ⟨w674330, -, -, w532452, -⟩ := n1 A X 𝓕 hN
  have cS : v556251 X 𝓕 S := (hS0.1 S hS).1
  have w093249 : D ⊆ X := fun x hx => cS.elim fun T u => (u.2.subset (hD hx)).1
  have w807418 : ∀ Z, v556251 X 𝓕 Z → v556251 D 𝓕 (Z ∩ D) := fun Z ⟨T, t, e⟩ =>
    ⟨T, t, Set.ext fun x => ⟨fun u => ⟨u.2, (e.subset u.1).2⟩, fun u => ⟨e.superset ⟨w093249 u.1, u.2⟩, u.1⟩⟩⟩
  have up : ∀ Y, v556251 D 𝓕 Y → ∃ Z, v556251 X 𝓕 Z ∧ Z ⊆ S ∧ Z ∩ D = Y := fun Y ⟨T, t, e⟩ =>
    ⟨{p ∈ X | ∀ f ∈ T, f p = 0} ∩ S, w674330 _ _ ⟨T, t, rfl⟩ cS, inter_subset_right, Set.ext fun x =>
      ⟨fun u => e.superset ⟨u.2, u.1.1.2⟩, fun u => ⟨⟨⟨w093249 (e.subset u).1, (e.subset u).2⟩, hD (e.subset u).1⟩, (e.subset u).1⟩⟩⟩
  have le : ∀ {Z Z'}, v556251 X 𝓕 Z → v556251 X 𝓕 Z' → Z ⊆ S → (Z ∩ D ⊆ Z' ∩ D ↔ Z ⊆ Z') := fun a b c =>
    ⟨fun u => h _ _ a b c (u.trans inter_subset_left), fun u => inter_subset_inter_left _ u⟩
  have lt : ∀ {Z Z'}, v556251 X 𝓕 Z → v556251 X 𝓕 Z' → Z ⊆ S → Z' ⊆ S → (Z ∩ D ⊂ Z' ∩ D ↔ Z ⊂ Z') := fun a b c d =>
    and_congr (le a b c) (not_congr (le b a d))
  have s1 : ∀ W, w989219 X 𝓕 W → W ⊆ S → w989219 D 𝓕 (W ∩ D) := fun W w c =>
    ⟨w807418 W w.1, by_contra fun u => w.2.1.elim fun x hx => h W ∅ w.1 hN.empty c (not_nonempty_iff_eq_empty.1 u).subset hx,
      fun Y Z y z u => by
        obtain ⟨Y, w223984, -, rfl⟩ := up Y y
        obtain ⟨Z, w617143, -, rfl⟩ := up Z z
        exact (w.2.2 Y Z w223984 w617143 (h W _ w.1 (hN.union _ _ w223984 w617143) c
          (u.trans (union_subset_union inter_subset_left inter_subset_left)))).imp
            (inter_subset_inter_left _) (inter_subset_inter_left _)⟩
  have s2 : ∀ Y, w989219 D 𝓕 Y → ∃ W, w989219 X 𝓕 W ∧ W ⊆ S ∧ W ∩ D = Y := fun Y y => by
    obtain ⟨W, w, c, rfl⟩ := up Y y.1
    exact ⟨W, ⟨w, y.2.1.mono inter_subset_left, fun Y Z a b u => (y.2.2 _ _ (w807418 Y a) (w807418 Z b) fun x hx =>
      (u hx.1).imp (fun v => ⟨v, hx.2⟩) fun v => ⟨v, hx.2⟩).imp (le w a c).1 (le w b c).1⟩, c, rfl⟩
  have ch : ∀ Z, v556251 X 𝓕 Z → Z ⊆ S → v043199 D 𝓕 (Z ∩ D) = v043199 X 𝓕 Z := fun Z z c => Set.ext fun n =>
    ⟨fun ⟨k, w456038, w475049⟩ => by
      choose W w247127 w187560 w850106 using fun i => s2 _ (w475049 i).1
      exact ⟨W, fun i i' u => (lt (w247127 i).1 (w247127 i').1 (w187560 i) (w187560 i')).1 (by rw [w850106, w850106]; exact w456038 u),
        fun i => ⟨w247127 i, (le (w247127 i).1 z (w187560 i)).1 (by rw [w850106]; exact (w475049 i).2)⟩⟩,
    fun ⟨k, w456038, w475049⟩ => ⟨fun i => k i ∩ D, fun i i' u => (lt (w475049 i).1.1 (w475049 i').1.1 ((w475049 i).2.trans c)
      ((w475049 i').2.trans c)).2 (w456038 u), fun i => ⟨s1 _ (w475049 i).1 ((w475049 i).2.trans c), inter_subset_inter_left _ (w475049 i).2⟩⟩⟩
  have w293545 : ∀ Z, v556251 X 𝓕 Z → Z ⊆ S → dim D 𝓕 (Z ∩ D) = dim X 𝓕 Z := fun Z z c => congrArg sSup (ch Z z c)
  have w309973 : ∀ W, w989219 X 𝓕 W → W ⊆ S →
      w316019 D 𝓕 (fun Y => ∃ T, w060384 T ∧ T ⊆ S ∧ Y = T ∩ D) (W ∩ D) = w316019 X 𝓕 w060384 W := fun W w c => by
    obtain ⟨T, ⟨t1, t2⟩, w823203⟩ := hS0.2 W w
    have w014643 : T ⊆ S := w823203 ⟨hS, c⟩
    have a : IsLeast {n | ∃ Y, (∃ T, w060384 T ∧ T ⊆ S ∧ Y = T ∩ D) ∧ W ∩ D ⊆ Y ∧ dim D 𝓕 Y = n} (dim X 𝓕 T) :=
      ⟨⟨_, ⟨T, t1, w014643, rfl⟩, inter_subset_inter_left _ t2, w293545 T (hS0.1 T t1).1 w014643⟩, by
        rintro _ ⟨_, ⟨T', u1, w780697, rfl⟩, w991243, rfl⟩
        rw [w293545 T' (hS0.1 T' u1).1 w780697]
        exact w532452 _ _ (w823203 ⟨u1, (le w.1 (hS0.1 T' u1).1 c).1 w991243⟩)⟩
    have b : IsLeast {n | ∃ T, w060384 T ∧ W ⊆ T ∧ dim X 𝓕 T = n} (dim X 𝓕 T) :=
      ⟨⟨T, t1, t2, rfl⟩, by rintro _ ⟨T', u1, w780697, rfl⟩; exact w532452 _ _ (w823203 ⟨u1, w780697⟩)⟩
    unfold w316019
    rw [a.csInf_eq, b.csInf_eq, w293545 W w.1 c]
  have w930378 : v043199 D 𝓕 D = v043199 X 𝓕 S := (congrArg _ (inter_eq_right.2 hD).symm).trans (ch S cS subset_rfl)
  refine ⟨⟨empty_inter D ▸ w807418 ∅ hN.empty, fun Y Z y z => ?_, fun 𝒞 ⟨Y, hY⟩ c => ?_, ?_⟩, s1, w930378, ⟨?_, fun Y y => ?_⟩,
    fun o V v => ?_⟩
  · obtain ⟨Y, w223984, -, rfl⟩ := up Y y
    obtain ⟨Z, w617143, -, rfl⟩ := up Z z
    rw [← union_inter_distrib_right]
    exact w807418 _ (hN.union _ _ w223984 w617143)
  · obtain ⟨Z, ⟨w617143, w020316, w209388⟩, m⟩ := hN.wf {Z | v556251 X 𝓕 Z ∧ Z ⊆ S ∧ Z ∩ D ∈ 𝒞}
      ((up Y (c Y hY)).elim fun Z u => ⟨Z, u.1, u.2.1, by rw [u.2.2]; exact hY⟩) fun _ u => u.1
    refine ⟨Z ∩ D, w209388, fun Y' y u => ?_⟩
    obtain ⟨Z', a, b, rfl⟩ := up Y' (c Y' y)
    exact inter_subset_inter_left _ (m ⟨a, b, y⟩ ((le a w617143 b).1 u))
  · show BddAbove (v043199 D 𝓕 D)
    rw [w930378]
    refine BddAbove.mono (t := v043199 X 𝓕 X) ?_ hN.bdd
    rintro n ⟨k, w456038, w475049⟩
    exact ⟨k, w456038, fun i => ⟨(w475049 i).1, (w475049 i).2.trans fun x hx => cS.elim fun T u => (u.2.subset hx).1⟩⟩
  · rintro _ ⟨T, t1, t2, rfl⟩
    exact s1 T (hS0.1 T t1) t2
  · obtain ⟨W, w, c, rfl⟩ := s2 Y y
    obtain ⟨T, ⟨t1, t2⟩, w823203⟩ := hS0.2 W w
    refine ⟨T ∩ D, ⟨⟨T, t1, w823203 ⟨hS, c⟩, rfl⟩, inter_subset_inter_left _ t2⟩, ?_⟩
    rintro _ ⟨⟨T', u1, w780697, rfl⟩, w991243⟩
    exact inter_subset_inter_left _ (w823203 ⟨u1, (le w.1 (hS0.1 T' u1).1 c).1 w991243⟩)
  · obtain ⟨V, v1, v2, rfl⟩ := s2 V v
    refine ((o V v1).image (· ∩ D)).subset fun Y y => ?_
    obtain ⟨W, w, c, rfl⟩ := s2 Y y.1
    refine ⟨W, ⟨w, (le w.1 v1.1 c).1 y.2.1, fun W' w' u u' => ?_⟩, rfl⟩
    rw [← w309973 W w c, ← w309973 W' w' (u'.trans v2)]
    exact y.2.2 _ (s1 W' w' (u'.trans v2)) ((lt w.1 w'.1 c (u'.trans v2)).2 u) (inter_subset_inter_left _ u')

end v805736.w411425
