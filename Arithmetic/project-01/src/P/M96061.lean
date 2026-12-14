import P.M91539

namespace w439130.w733592

def w983540 : Prop := w312072 → w104801 → w583400

def w739175 : Prop := w583400 → w446477

def w047818 : Prop := w446477 → w401509 → w111525

def w144540 : Prop := w111525 → v893284

def w769395 : Prop := v893284 → v719383 → v304901

def w865520 : Prop := v893284 → v719383 → w848776

def w157819 : Prop := v071225 → w376600 → w115967 → w848776 → w634168

def w263140 : Prop := v249888 → v304901 → w634168 → w372801

def w284936 : Prop := w372801 → w170853 → w151512

def w220854 : Prop := w151512 → w635156

def w927896 : Prop := w635156 → w436947

structure w836271 : Prop where
  w388525 : w312072
  w295393 : w104801
  w785602 : w983540
  w321703 : w739175
  w045412 : w401509
  retraction : w047818
  localFrame : w144540
  evaluation : v719383
  compactness : v071225
  w572097 : w376600
  w853583 : w115967
  w454296 : w769395
  w729013 : w865520
  w169604 : w157819
  w283947 : w263140
  w757295 : w170853
  w711123 : w284936
  w687776 : w220854
  w512694 : w927896

theorem w333453 (s : w836271) (frames : v249888) : w151512 ∧ w635156 ∧ w436947 := by
  have w388525 : w312072 := s.w388525
  have w295393 : w104801 := s.w295393
  have w785602 : w583400 := s.w785602 w388525 w295393
  have w321703 : w446477 := s.w321703 w785602
  have w045412 : w401509 := s.w045412
  have retraction : w111525 := s.retraction w321703 w045412
  have localFrame : v893284 := s.localFrame retraction
  have evaluation : v719383 := s.evaluation
  have compactness : v071225 := s.compactness
  have w572097 : w376600 := s.w572097
  have w853583 : w115967 := s.w853583
  have w454296 : v304901 := s.w454296 localFrame evaluation
  have w729013 : w848776 := s.w729013 localFrame evaluation
  have w169604 : w634168 := s.w169604 compactness w572097 w853583 w729013
  have w283947 : w372801 := s.w283947 frames w454296 w169604
  have w757295 : w170853 := s.w757295
  have w711123 : w151512 := s.w711123 w283947 w757295
  have w687776 : w635156 := s.w687776 w711123
  have w512694 : w436947 := s.w512694 w687776
  exact ⟨w711123, w687776, w512694⟩

end w439130.w733592
