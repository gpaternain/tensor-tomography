import ABPatch

open OnePatch.RankTwo OnePatch.Physical.Geometry.Contour

-- Local statements in metric coordinates at any marked direction
#check LocalAtlas.theoremA
#check LocalAtlas.theoremB
#check LocalAtlas.theoremA_scalar
#check LocalAtlas.theoremB_scalar
#check LocalAtlas.theoremB_fibre
#check LocalAtlas.theoremB_scalar_fibre
#check LocalAtlas.theoremB_patch
#check LocalAtlas.theoremB_scalar_patch
#check extension_on_patch
#print axioms LocalAtlas.theoremB_patch
#print axioms LocalAtlas.theoremB_scalar_patch
#print axioms LocalAtlas.theoremA
#print axioms LocalAtlas.theoremB
#print axioms LocalAtlas.theoremA_scalar
#print axioms LocalAtlas.theoremB_scalar
#print axioms LocalAtlas.theoremB_fibre
#print axioms LocalAtlas.theoremB_scalar_fibre

-- What the data, extension and conclusions mean
#print AngularBall
#print realAngles
#print LocalAtlas.TensorGerm
#print OnePatch.Polarization.Symmetric
#print OnePatch.Boundary.diag
#print SmoothMetric
#print LocalAtlas.Coordinates
#print LocalAtlas.chart
#print LocalAtlas.field
#print LocalAtlas.transport
#check LocalAtlas.field_base
#check LocalAtlas.unit_speed
#check LocalAtlas.metric_coordinates
#check LocalAtlas.transport_lift
#check LocalAtlas.tensor_germ_iff
#check LocalAtlas.chart_analytic
#check metricFrame_spec
#print leviFrame
#check leviFrame_metric
#check leviFrame_torsion
#check leviFrame_unique

-- Arbitrary analytic velocity charts in an orthonormal frame
#print VelocityChart
#print VelocityChart.tensorFields
#print OnePatch.Geometry.Regular
#print FrameTransport
#check FrameTransport.theoremA
#check FrameTransport.theoremB
#check FrameTransport.theoremA_scalar
#check FrameTransport.theoremB_scalar
#print axioms FrameTransport.theoremA
#print axioms FrameTransport.theoremB
#print axioms FrameTransport.theoremA_scalar
#print axioms FrameTransport.theoremB_scalar
#print Mixed
#check Mixed.change_frame
#check Mixed.pull
#check Mixed.tensor_trace
#check ContactChart.Adapted.angular_germ
#check FrameTransport.weighted_extension
#check FrameTransport.tensor_contact_of_extension
#check scalar_zero_of_regular_pair
